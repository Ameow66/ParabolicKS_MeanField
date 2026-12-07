module

public import ParabolicKS.AnnularOccupation

@[expose] public section
noncomputable section
open Real MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal Topology

namespace ParabolicKS

attribute [local instance] pathMeas pathBorel

def lagGaussian (d : ℕ) : Measure (Space d) :=
  (Measure.pi (fun _ : Fin d => gaussianReal 0 2)).map (WithLp.toLp 2)

instance (d : ℕ) : IsProbabilityMeasure (lagGaussian d) := by
  unfold lagGaussian
  exact (hasLaw_map (P := Measure.pi (fun _ : Fin d => gaussianReal 0 2))
    (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable.aemeasurable).isProbabilityMeasure_iff.mp inferInstance

theorem lagGaussian_zero {d : ℕ} (hd : 0<d) : lagGaussian d {0}=0 := by
  let k : Fin d := ⟨0,hd⟩
  let μ := Measure.pi (fun _ : Fin d => gaussianReal 0 2)
  have hm := (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable
  let : NullSingletonClass (gaussianReal 0 2) := nullSingletonClass_gaussianReal (by norm_num)
  have he : (WithLp.toLp 2) ⁻¹' ({0} : Set (Space d)) ⊆ (fun z : Fin d → ℝ => z k) ⁻¹' {0} := by
    intro z hz
    exact congrArg (fun w : Space d => w k) (show WithLp.toLp 2 z = (0 : Space d) from hz)
  rw [lagGaussian,Measure.map_apply hm (measurableSet_singleton _)]
  apply le_antisymm ((measure_mono he).trans ?_) bot_le
  change μ ((fun z : Fin d → ℝ => z k) ⁻¹' {0}) ≤ 0
  rw [(measurePreserving_eval (fun _ : Fin d => gaussianReal 0 2) k).measure_preimage (measurableSet_singleton _).nullMeasurableSet,
    measure_singleton]

theorem brownian_on_window {d T Ω} [MeasurableSpace Ω] {P : Measure Ω}
    (B : Fin d → ℝ≥0 → Ω → ℝ) (hb : ∀ k, IsBrownianReal (B k) P) (hT : 0 ≤ T) :
    ∃ Z : Ω → Path d T, Measurable Z ∧ ∀ᵐ ω ∂P, ∀ t : Time T,
      Z ω t = sqrt 2 • (WithLp.toLp 2 (fun k : Fin d => B k t.val.toNNReal ω) : Space d) := by
  let : Nonempty (Time T) := ⟨⟨0,le_rfl,hT⟩⟩
  let u := TopologicalSpace.denseSeq (Time T)
  let ev (z : Path d T) (n : ℕ) := z (u n)
  have hev : Measurable ev := .of_eval (fun n => (continuous_eval_const (u n)).measurable)
  have hinj : Injective ev := fun X Y h => ContinuousMap.ext (fun t => congrFun
    ((TopologicalSpace.denseRange_denseSeq _).equalizer X.continuous Y.continuous h) t)
  obtain ⟨F,hF,hleft⟩ := (hev.measurableEmbedding hinj).exists_measurable_extend
    (measurable_id (α := Path d T)) (fun _ => ⟨0⟩)
  let Y (ω : Ω) (n : ℕ) := sqrt 2 • (WithLp.toLp 2 (fun k : Fin d => B k (u n).val.toNNReal ω) : Space d)
  have hY : AEMeasurable Y P := .of_eval (fun n =>
    ((PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable.comp_aemeasurable
      (.of_eval (fun k => (hb k).toIsPreBrownianReal.aemeasurable (u n).val.toNNReal))).const_smul (sqrt 2))
  let Z := F ∘ hY.mk Y
  refine ⟨Z,hF.comp hY.measurable_mk,?_⟩
  filter_upwards [hY.ae_eq_mk,ae_all_iff.2 (fun k => (hb k).cont)] with ω hω hc t
  have ht : Continuous (fun t : Time T => t.val.toNNReal) := by fun_prop
  let z : Path d T := ⟨fun t => sqrt 2 • (WithLp.toLp 2 (fun k : Fin d => B k t.val.toNNReal ω) : Space d),
    ((PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp (continuous_pi (fun k => (hc k).comp ht))).const_smul (sqrt 2)⟩
  change F (hY.mk Y ω) t=z t
  rw [← hω,show Y ω=ev z from rfl,show F (ev z)=z from congrFun hleft z]

theorem normalizedLag_law {d T Ω} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (B : Fin d → ℝ≥0 → Ω → ℝ) (hb : ∀ k, IsBrownianReal (B k) P)
    (hind : iIndepFun (fun k ω t => B k t ω) P) {Z : Ω → Path d T}
    (he : ∀ᵐ ω ∂P, ∀ t : Time T, Z ω t = sqrt 2 • (WithLp.toLp 2 (fun k : Fin d => B k t.val.toNNReal ω) : Space d))
    {t u : ℝ} (ht : t ∈ Ioc 0 T) (hu : u ∈ Ioc 0 t) :
    HasLaw (fun ω => normalizedLag (Z ω) t u) (lagGaussian d) P := by
  let s := (t-u).toNNReal
  let t' := t.toNNReal
  let c := sqrt 2/sqrt u
  let f (z : ℝ≥0 → ℝ) := c*(z t'-z s)
  have hf : Measurable f := measurable_const.mul ((measurable_pi_apply _).sub (measurable_pi_apply _))
  have hI := hind.comp (fun _ => f) (fun _ => hf)
  have hd : (nndist (t':ℝ) (s:ℝ) : ℝ) = u := by
    rw [coe_nndist,Real.dist_eq]
    simp only [s,t',Real.coe_toNNReal _ ht.1.le,Real.coe_toNNReal _ (sub_nonneg.mpr hu.2),sub_sub_cancel,abs_of_pos hu.1]
  have hl (k : Fin d) : HasLaw (fun ω => f (fun t => B k t ω)) (gaussianReal 0 2) P := by
    have H := gaussianReal_const_mul ((hb k).toIsPreBrownianReal.hasLaw_sub t' s) c
    rw [mul_zero] at H
    have hv : (HMul.hMul (α := ℝ≥0) (β := ℝ≥0) (γ := ℝ≥0) ⟨c^2,sq_nonneg c⟩ (nndist (t':ℝ) (s:ℝ))) = 2 := by
      apply NNReal.eq
      change c^2*(nndist (t':ℝ) (s:ℝ):ℝ)=2
      rw [hd]; dsimp only [c]; rw [div_pow,sq_sqrt hu.1.le,sq_sqrt (by norm_num : (0:ℝ)≤2),div_mul_cancel₀ _ hu.1.ne']
    exact (congrArg (fun v => HasLaw (fun ω => c*(B k t' ω-B k s ω)) (gaussianReal 0 v) P) hv).mp H
  have H := (hasLaw_map (P := Measure.pi (fun _ : Fin d => gaussianReal 0 2))
    (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable.aemeasurable).comp (hI.hasLaw_pi hl)
  apply H.congr
  filter_upwards [he] with ω hω
  have htT : t ∈ Icc 0 T := ⟨ht.1.le,ht.2⟩
  have hsT : t-u ∈ Icc 0 T := ⟨sub_nonneg.mpr hu.2,by linarith [ht.2,hu.1]⟩
  unfold normalizedLag
  simp only [atTime,dite_eq_left htT,dite_eq_left hsT,hω]
  ext k
  change (sqrt u)⁻¹*(sqrt 2*B k t' ω-sqrt 2*B k s ω)=c*(B k t' ω-B k s ω)
  dsimp only [c]; ring

end ParabolicKS
