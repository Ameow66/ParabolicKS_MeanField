module

public import ParabolicKS.Residual
public import ParabolicKS.PredictableStep

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace ParabolicKS

def prefixPath {d T S} (hST : S ≤ T) (z : Path d T) : Path d S where
  toFun t := z ⟨t.val,t.prop.1,t.prop.2.trans hST⟩
  continuous_toFun := z.continuous.comp (continuous_subtype_val.subtype_mk _)

theorem atTime_prefixPath {d T S} (hST : S ≤ T) (z : Path d T) {t : ℝ} (ht : t ∈ Icc 0 S) :
    atTime (prefixPath hST z) t = atTime z t := by
  simp [atTime,prefixPath,ht,show t ∈ Icc 0 T from ⟨ht.1,ht.2.trans hST⟩]

theorem source_prefixPath {d T S ε} (hST : S ≤ T) (hε : 0 ≤ ε) (χ decay : ℝ)
    (z : Path d T) (x : Space d) {t : ℝ} (ht : t ∈ Icc 0 S) :
    source χ decay ε (prefixPath hST z) t x = source χ decay ε z t x := by
  unfold source
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le (le_max_right _ _)] at hr
  simp only [atTime_prefixPath hST z ⟨hr.1,hr.2.trans (max_le (by linarith [ht.2]) (ht.1.trans ht.2))⟩]

theorem driftAlong_prefixPath {d N T χ R S ε} (c : Continuum d T χ R) (mode : Convention)
    (hST : S ≤ T) (hε : 0 ≤ ε) (X : Fin N → Path d T) (i : Fin N) {t : ℝ} (ht : t ∈ Icc 0 S) :
    driftAlong c mode ε (fun j => prefixPath hST (X j)) i t = driftAlong c mode ε X i t := by
  simp only [driftAlong,particleDrift,atTime_prefixPath hST _ ht,source_prefixPath hST hε _ _ _ _ ht]

theorem particle_residual_prefix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d N T χ R ε} {c : Continuum d T χ R} {mode} (sys : Coupling (N := N) P c mode ε)
    (hε : 0 ≤ ε) : ∀ᵐ ω ∂P, ∀ {S : ℝ} (hs : S ≤ T) (i : Fin N) (t : Time S),
      residual c mode ε (fun j => prefixPath hs (sys.particle j ω)) i t =
        sys.drivers.initial i ω + Real.sqrt 2 • sys.drivers.motion i t.val.toNNReal ω := by
  filter_upwards [sys.particle_eq] with ω hω S hs i t
  let t' : Time T := ⟨t.val,t.prop.1,t.prop.2.trans hs⟩
  have he := hω i t'
  have hI : (∫ r in (0:ℝ)..t.val, driftAlong c mode ε (fun j => prefixPath hs (sys.particle j ω)) i r) =
      ∫ r in (0:ℝ)..t.val, driftAlong c mode ε (fun j => sys.particle j ω) i r := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le t.prop.1] at hr
    exact driftAlong_prefixPath c mode hs hε _ i ⟨hr.1,hr.2.trans t.prop.2⟩
  unfold residual
  rw [hI]
  exact sub_eq_iff_eq_add.mpr he

section
local instance pathMeas (d : ℕ) (S : ℝ) : MeasurableSpace (Path d S) := borel _
local instance pathBorel (d : ℕ) (S : ℝ) : BorelSpace (Path d S) := ⟨rfl⟩

/-- Inverting the residual on a dense sequence recovers the *entire* path prefix.
The inverse is defined everywhere measurably; only its values on realized drivers matter. -/
theorem recover_from_residual {d N T χ R S ε} (hd : 2 ≤ d) (hN : 2 ≤ N)
    (hT : 0 ≤ T) (hχ : 0 ≤ χ) (hε : 0 < ε) (hS : 0 ≤ S) (c : Continuum d T χ R)
    (mode : Convention) (u : ℕ → Time S) (hu : DenseRange u) :
    ∃ F : (Fin N → ℕ → Space d) → Fin N → Path d S,
      Measurable F ∧ ∀ X, F (fun i n => residual c mode ε X i (u n)) = X := by
  let f (X : Fin N → Path d S) (i : Fin N) (n : ℕ) := residual c mode ε X i (u n)
  have hm : Measurable f := .of_eval fun i => .of_eval fun n =>
    (continuous_residual_path hd hN hT hχ hε c mode i (u n)).measurable
  have hinj : Function.Injective f := by
    intro X Y h
    apply residual_injective hd hN hT hχ hε c mode
    funext i
    exact hu.equalizer (continuous_residual_time hd hN hT hχ hε hS c mode X i)
      (continuous_residual_time hd hN hT hχ hε hS c mode Y i) (congrFun h i)
  obtain ⟨F,hF,he⟩ := (hm.measurableEmbedding hinj).exists_measurable_extend
    (measurable_id (α := Fin N → Path d S)) (fun _ => ⟨0⟩)
  exact ⟨F,hF,congrFun he⟩

/-- Past data used for one mesh step can be chosen to reconstruct every actual particle
up to the mesh boundary. This follows from the coupled particle equation itself. -/
theorem particle_past_representation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d N T χ R ε} (hd : 2 ≤ d) (hN : 2 ≤ N) (hχ : 0 ≤ χ) (hε : 0 < ε)
    {c : Continuum d T χ R} {mode} (sys : Coupling (N := N) P c mode ε)
    (s : ℝ≥0) (hs : (s:ℝ) ≤ T) (u : ℕ → Time (s:ℝ)) (hu : DenseRange u) :
    ∃ F : Past d N → Fin N → Path d (s:ℝ), Measurable F ∧
      ∀ᵐ ω ∂P, F (pastAt sys.drivers (s := s)
        (fun n => ⟨(u n).val.toNNReal,by simpa using Real.toNNReal_le_toNNReal (u n).prop.2⟩) ω) =
        fun i => prefixPath hs (sys.particle i ω) := by
  obtain ⟨G,hG,hGX⟩ := recover_from_residual hd hN (s.coe_nonneg.trans hs) hχ hε
    s.coe_nonneg c mode u hu
  let W (y : Past d N) (i : Fin N) (n : ℕ) := y.1 i +
    Real.sqrt 2 • (WithLp.toLp 2 (fun k : Fin d => y.2 (i,k) n) : Space d)
  have hmW : Measurable W := by
    apply Measurable.of_eval; intro i
    apply Measurable.of_eval; intro n
    have hk : Measurable (fun y : Past d N => fun k : Fin d => y.2 (i,k) n) :=
      .of_eval fun k => (measurable_pi_apply n).comp ((measurable_pi_apply (i,k)).comp measurable_snd)
    have hv := ((PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable.comp hk).const_smul (Real.sqrt 2)
    simpa only [Function.comp_def,Pi.smul_def,Pi.add_def] using
      (((measurable_pi_apply i).comp (measurable_fst (β := (Fin N × Fin d) → ℕ → ℝ))).add hv)
  refine ⟨G ∘ W,hG.comp hmW, ?_⟩
  filter_upwards [particle_residual_prefix sys hε.le] with ω hω
  let X (i : Fin N) := prefixPath hs (sys.particle i ω)
  apply Eq.trans _ (hGX X)
  apply congrArg G
  funext i n
  exact (hω hs i (u n)).symm

theorem particle_prefix_indep_increment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d N T χ R ε} (hd : 2 ≤ d) (hN : 2 ≤ N)
    (hχ : 0 ≤ χ) (hε : 0 < ε) {c : Continuum d T χ R} {mode}
    (sys : Coupling (N := N) P c mode ε) (s Δ : ℝ≥0) (hs : (s:ℝ) ≤ T) :
    IndepFun (fun ω i => prefixPath hs (sys.particle i ω))
      (fun ω (ik : Fin N × Fin d) => sys.drivers.motion ik.1 (s+Δ) ω ik.2 -
        sys.drivers.motion ik.1 s ω ik.2) P := by
  let : Nonempty (Time (s:ℝ)) := ⟨⟨0,le_rfl,s.coe_nonneg⟩⟩
  let u := TopologicalSpace.denseSeq (Time (s:ℝ))
  let v (n : ℕ) : Iic s := ⟨(u n).val.toNNReal, by simpa using Real.toNNReal_le_toNNReal (u n).prop.2⟩
  obtain ⟨F,hF,hFX⟩ := particle_past_representation hd hN hχ hε sys s hs u
    (TopologicalSpace.denseRange_denseSeq _)
  exact ((mesh_increment_indep_past sys.drivers s Δ v).comp hF measurable_id).congr hFX .rfl

/-- The one-step Fourier estimate with coefficients and test weights evaluated on
the physical cloud up to s. The next Brownian increment starts precisely at s. -/
theorem physical_fourier_mesh_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d N T χ R ε} (hd : 2 ≤ d) (hN : 2 ≤ N)
    (hχ : 0 ≤ χ) (hε : 0 < ε) {c : Continuum d T χ R} {mode}
    (sys : Coupling (N := N) P c mode ε) (s Δ : ℝ≥0) (hs : (s:ℝ) ≤ T) (ζ : Space d)
    (m : (Fin N → Path d (s:ℝ)) → Fin N → ℝ) (hm : Measurable m)
    (hm1 : ∀ X j, |m X j| ≤ 1) (W : (Fin N → Path d (s:ℝ)) → ℝ≥0∞)
    (hW : Measurable W) (θ : ℝ) :
    let X := fun ω i => prefixPath hs (sys.particle i ω)
    (∫⁻ ω, W (X ω) * ENNReal.ofReal (Real.exp (θ * ∑ ik : Fin N × Fin d,
      ((N:ℝ)⁻¹*m (X ω) ik.1*ζ ik.2)*
        (sys.drivers.motion ik.1 (s+Δ) ω ik.2 - sys.drivers.motion ik.1 s ω ik.2))) ∂P)
      ≤ (∫⁻ ω, W (X ω) ∂P)*ENNReal.ofReal (Real.exp ((‖ζ‖^2/N)*Δ*θ^2/2)) := by
  let : Nonempty (Time (s:ℝ)) := ⟨⟨0,le_rfl,s.coe_nonneg⟩⟩
  let u := TopologicalSpace.denseSeq (Time (s:ℝ))
  let v (n : ℕ) : Iic s := ⟨(u n).val.toNNReal, by simpa using Real.toNNReal_le_toNNReal (u n).prop.2⟩
  obtain ⟨F,hF,hFX⟩ := particle_past_representation hd hN hχ hε sys s hs u
    (TopologicalSpace.denseRange_denseSeq _)
  let X := fun ω i => prefixPath hs (sys.particle i ω)
  let Y := fun ω => F (pastAt sys.drivers v ω)
  have he : Y =ᵐ[P] X := hFX
  let H (Z : Ω → Fin N → Path d (s:ℝ)) (ω : Ω) := W (Z ω) * ENNReal.ofReal
    (Real.exp (θ * ∑ ik : Fin N × Fin d, ((N:ℝ)⁻¹*m (Z ω) ik.1*ζ ik.2)*
      (sys.drivers.motion ik.1 (s+Δ) ω ik.2-sys.drivers.motion ik.1 s ω ik.2)))
  change (∫⁻ ω, H X ω ∂P) ≤ (∫⁻ ω, W (X ω) ∂P)*_
  rw [show (∫⁻ ω, H X ω ∂P) = ∫⁻ ω, H Y ω ∂P from lintegral_congr_ae (by
    filter_upwards [he] with ω hω; simp only [H,hω])]
  rw [show (∫⁻ ω, W (X ω) ∂P) = ∫⁻ ω, W (Y ω) ∂P from lintegral_congr_ae (by
    filter_upwards [he] with ω hω; rw [hω])]
  exact fourier_mesh_step (by omega) sys.drivers s Δ v ζ (m ∘ F) (hm.comp hF)
    (fun y => hm1 (F y)) (W ∘ F) (hW.comp hF) θ

end
end ParabolicKS
