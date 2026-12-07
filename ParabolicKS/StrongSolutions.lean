module

public import ParabolicKS.Picard
public import ParabolicKS.TrajectoryStability

@[expose] public section
noncomputable section
open Real MeasureTheory ProbabilityTheory Set Function
open scoped NNReal

namespace ParabolicKS

attribute [local instance] pathMeas pathBorel

theorem particle_path_solver {d N T χ R ε} (hd : 2 ≤ d) (hN : 2 ≤ N) (hT : 0 ≤ T)
    (hχ : 0 ≤ χ) (hε : 0 < ε) (c : Continuum d T χ R) (mode : Convention) :
    ∃ S : (Fin N → Path d T) → Fin N → Path d T, Measurable S ∧ ∀ W X, X=S W ↔
      ∀ i (t : Time T), X i t = W i t+∫ r in (0:ℝ)..t.val,driftAlong c mode ε X i r := by
  obtain ⟨_,L,_,hL,H⟩ := particleDrift_bounds hd hN hT hχ hε c
  apply measurable_volterra_solver hT hL _ (integrableOn_driftAlong hd hN hT hχ hε c mode)
  intro X Y i t A hA he
  apply (H mode X Y i t.val t.prop).2 A hA
  intro j r hr
  have hrT : r ∈ Icc 0 T := ⟨hr.1,hr.2.trans t.prop.2⟩
  simpa only [atTime,dite_eq_left hrT] using he j ⟨r,hrT⟩ hr.2

theorem reference_path_solver {d T χ R} (hT : 0 ≤ T) (c : Continuum d T χ R) :
    ∃ S : Path d T → Path d T, Measurable S ∧ ∀ W X, X=S W ↔
      ∀ t : Time T, X t = W t+∫ r in (0:ℝ)..t.val,c.drift r (atTime X r) := by
  let b (X : Fin 1 → Path d T) (i : Fin 1) (r : ℝ) := c.drift r (atTime (X i) r)
  have hR := (densityLaw_bounds c (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT⟩)).1
  have hI X i : IntegrableOn (b X i) (Icc 0 T) := by
    apply (integrableOn_const measure_Icc_lt_top.ne (C := R)).mono'
      (c.drift_meas.comp (measurable_id.prodMk (measurable_atTime _))).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with r hr
    exact (densityLaw_bounds c hr).2.2.1 _
  obtain ⟨S,hS,H⟩ := measurable_volterra_solver hT hR b hI (by
    intro X Y i t A _ hXY
    apply ((densityLaw_bounds c t.prop).2.2.2 _ _).trans
    exact mul_le_mul_of_nonneg_left (by simpa only [atTime,dite_eq_left t.prop] using hXY i t le_rfl) hR)
  let F (W : Path d T) := S (fun _ => W) 0
  refine ⟨F,(measurable_pi_apply 0).comp (hS.comp (Measurable.of_eval (fun _ => measurable_id))),?_⟩
  intro W X
  have eqv : (fun _ : Fin 1 => X)=S (fun _ => W) ↔ X=F W := by
    constructor
    · exact fun he => congrFun he 0
    · intro he; funext i; fin_cases i; exact he
  rw [← eqv,H]
  exact ⟨fun h t => h 0 t,fun h _ t => h t⟩

abbrev SampledInput (d : ℕ) := Space d × (Fin d → ℕ → ℝ)

def sampledInput {d N T Ω} [MeasurableSpace Ω] {P : Measure Ω} {ρ₀}
    (D : Drivers d N P ρ₀) (u : ℕ → Time T) (i : Fin N) (ω : Ω) : SampledInput d :=
  (D.initial i ω,fun k n => D.motion i (u n).val.toNNReal ω k)

theorem sampledInput_aemeasurable {d N T Ω} [MeasurableSpace Ω] {P : Measure Ω} {ρ₀}
    (D : Drivers d N P ρ₀) (u : ℕ → Time T) (i : Fin N) : AEMeasurable (sampledInput D u i) P :=
  (D.initial_law i).aemeasurable.prodMk (AEMeasurable.of_eval (fun k => AEMeasurable.of_eval
    (fun n => (D.brownian i k).toIsPreBrownianReal.aemeasurable (u n).val.toNNReal)))

theorem additive_driver_decoder {d T} (u : ℕ → Time T) (hu : DenseRange u) :
    ∃ G : SampledInput d → Path d T, Measurable G ∧
      ∀ {N Ω} [MeasurableSpace Ω] {P : Measure Ω} {ρ₀} (D : Drivers d N P ρ₀),
        ∀ᵐ ω ∂P, ∀ i (t : Time T), G (sampledInput D u i ω) t =
          D.initial i ω+sqrt 2 • D.motion i t.val.toNNReal ω := by
  let ev (X : Path d T) (n : ℕ) := X (u n)
  have hm : Measurable ev := .of_eval (fun n => (continuous_eval_const (u n)).measurable)
  have hinj : Injective ev := fun X Y h => ContinuousMap.ext (fun t => congrFun (hu.equalizer X.continuous Y.continuous h) t)
  obtain ⟨F,hF,hleft⟩ := (hm.measurableEmbedding hinj).exists_measurable_extend
    (measurable_id (α := Path d T)) (fun _ => ⟨0⟩)
  let W (z : SampledInput d) (n : ℕ) := z.1+sqrt 2 • (WithLp.toLp 2 (fun k : Fin d => z.2 k n) : Space d)
  have hW : Measurable W := by
    apply Measurable.of_eval
    intro n
    have hk : Measurable (fun z : SampledInput d => fun k => z.2 k n) :=
      .of_eval fun k => (measurable_pi_apply n).comp ((measurable_pi_apply k).comp measurable_snd)
    have hv := ((PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable.comp hk).const_smul (sqrt 2)
    simpa only [W,Function.comp_def,Pi.smul_def,Pi.add_def] using (measurable_fst.add hv)
  refine ⟨F ∘ W,hF.comp hW,?_⟩
  intro N Ω _ P ρ₀ D
  filter_upwards [ae_all_iff.2 (fun i => ae_all_iff.2 (fun k => (D.brownian i k).cont))] with ω hb i t
  have ht : Continuous (fun t : Time T => t.val.toNNReal) := by fun_prop
  have hb' : Continuous (fun t : Time T => D.motion i t.val.toNNReal ω) := by
    exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp (continuous_pi (fun k => (hb i k).comp ht))
  let Z : Path d T := ⟨fun t => D.initial i ω+sqrt 2 • D.motion i t.val.toNNReal ω,
    continuous_const.add (hb'.const_smul (sqrt 2))⟩
  have he : W (sampledInput D u i ω) = ev Z := rfl
  change F (W (sampledInput D u i ω)) t = Z t
  rw [he,show F (ev Z)=Z from congrFun hleft Z]

/-- Every admissible set of drivers gives a synchronous pair of continuous solutions.
Both solution maps are Borel and the pathwise equations characterise them uniquely. -/
theorem exists_coupling {d N T χ R ε Ω} [MeasurableSpace Ω] {P : Measure Ω}
    (c : Continuum d T χ R) (D : Drivers d N P (c.density 0)) (mode : Convention)
    (hd : 2 ≤ d) (hN : 2 ≤ N) (hT : 0 ≤ T) (hχ : 0 ≤ χ) (hε : 0 < ε) :
    ∃ sys : Coupling (N := N) P c mode ε, sys.drivers=D := by
  let : Nonempty (Time T) := ⟨⟨0,le_rfl,hT⟩⟩
  let u := TopologicalSpace.denseSeq (Time T)
  obtain ⟨G,hG,hW⟩ := additive_driver_decoder (d := d) u (TopologicalSpace.denseRange_denseSeq _)
  obtain ⟨S,hS,he⟩ := particle_path_solver hd hN hT hχ hε c mode
  obtain ⟨F,hF,hf⟩ := reference_path_solver hT c
  let W (ω : Ω) (i : Fin N) := G (sampledInput D u i ω)
  have hWm (i : Fin N) : AEMeasurable (fun ω => W ω i) P := hG.comp_aemeasurable (sampledInput_aemeasurable D u i)
  exact ⟨{drivers := D,particle := fun i ω => S (W ω) i,reference := fun i ω => F (W ω i)
          particle_meas := fun i => (measurable_pi_apply i).comp_aemeasurable (hS.comp_aemeasurable (.of_eval hWm))
          reference_meas := fun i => hF.comp_aemeasurable (hWm i)
          particle_eq := (hW D).mono (fun ω H i t => by
            rw [← H i t]; exact (he _ _).mp rfl i t)
          reference_eq := (hW D).mono (fun ω H i t => by
            rw [← H i t]; exact (hf _ _).mp rfl t)},rfl⟩

end ParabolicKS
