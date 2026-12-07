module

public import ParabolicKS.MeshNoise

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace ParabolicKS

/-- Past data at a mesh boundary: all positions at time zero and countably many
observations of every noise coordinate at times up to that boundary. -/
abbrev Past (d N : ℕ) := (Fin N → Space d) × ((Fin N × Fin d) → ℕ → ℝ)

def pastAt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d N ρ₀}
    (D : Drivers d N P ρ₀) {s : ℝ≥0} (u : ℕ → Iic s) (ω : Ω) : Past d N :=
  (fun i => D.initial i ω, fun ik n => D.motion ik.1 (u n) ω ik.2)

/-- Exponential one-step estimate against an arbitrary nonnegative measurable
weight of the past. Both the coefficient vector and the weight may depend on the same past. -/
theorem predictable_exponential_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d N ρ₀} (D : Drivers d N P ρ₀)
    (s Δ : ℝ≥0) (u : ℕ → Iic s) (a : Past d N → (Fin N × Fin d) → ℝ)
    (ha : Measurable a) (v : ℝ)
    (hv : ∀ y, ∑ ik, (a y ik)^2 ≤ v)
    (W : Past d N → ℝ≥0∞) (hW : Measurable W) (t : ℝ) :
    (∫⁻ ω, W (pastAt D u ω) * ENNReal.ofReal (Real.exp (t * ∑ ik : Fin N × Fin d,
      a (pastAt D u ω) ik * (D.motion ik.1 (s+Δ) ω ik.2 - D.motion ik.1 s ω ik.2))) ∂P)
      ≤ (∫⁻ ω, W (pastAt D u ω) ∂P) * ENNReal.ofReal (Real.exp (v * Δ * t^2 / 2)) := by
  let Y := pastAt D u
  let Z (ω : Ω) (ik : Fin N × Fin d) := D.motion ik.1 (s+Δ) ω ik.2 - D.motion ik.1 s ω ik.2
  have hmY : AEMeasurable Y P :=
    (AEMeasurable.of_eval (fun i => (D.initial_law i).aemeasurable)).prodMk
      (.of_eval fun ik => .of_eval fun n => (D.brownian ik.1 ik.2).aemeasurable (u n))
  have hmZ : AEMeasurable Z P := .of_eval fun ik =>
    ((D.brownian ik.1 ik.2).aemeasurable _).sub ((D.brownian ik.1 ik.2).aemeasurable _)
  let μ := P.map Y
  let ν := P.map Z
  have hY : HasLaw Y μ P := hasLaw_map hmY
  have hZ : HasLaw Z ν P := hasLaw_map hmZ
  let _ : IsProbabilityMeasure ν := hZ.isProbabilityMeasure_iff.mp inferInstance
  have joint := (mesh_increment_indep_past D s Δ u).hasLaw_prod hY hZ
  let F (yz : Past d N × ((Fin N × Fin d) → ℝ)) :=
    ENNReal.ofReal (Real.exp (t * ∑ ik, a yz.1 ik * yz.2 ik))
  have hF : Measurable F := by dsimp [F]; fun_prop
  have hslice (y : Past d N) : Measurable (fun z : Fin N × Fin d → ℝ => F (y,z)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  let B := ENNReal.ofReal (Real.exp (v * Δ * t^2 / 2))
  have hinner (y : Past d N) : (∫⁻ z, F (y,z) ∂ν) ≤ B := by
    rw [← hZ.lintegral_comp (hslice y).aemeasurable]
    have hg := projected_increment_subgaussian D s (s+Δ) (a y)
    rw [← ofReal_integral_eq_lintegral_ofReal (hg.integrable_exp_mul t)
      (ae_of_all _ (fun ω => (Real.exp_pos _).le))]
    apply ENNReal.ofReal_le_ofReal
    refine (hg.mgf_le t).trans (Real.exp_le_exp.mpr ?_)
    have hd : (nndist ((s+Δ : ℝ≥0) : ℝ) (s : ℝ) : ℝ) = Δ := by
      simp [abs_of_nonneg Δ.coe_nonneg]
    have hcoe : ∀ x : ℝ, ((squaredWeight x : ℝ≥0) : ℝ) = x^2 := fun _ => rfl
    simp only [NNReal.coe_sum, NNReal.coe_mul, hcoe, hd, ← Finset.sum_mul]
    gcongr
    exact hv y
  calc
    _ = ∫⁻ yz, W yz.1 * F yz ∂μ.prod ν :=
      joint.lintegral_comp ((hW.comp measurable_fst).mul hF).aemeasurable
    _ = ∫⁻ y, ∫⁻ z, W y * F (y,z) ∂ν ∂μ :=
      lintegral_prod _ ((hW.comp measurable_fst).mul hF).aemeasurable
    _ ≤ ∫⁻ y, W y * B ∂μ := by
      apply lintegral_mono
      intro y
      change (∫⁻ z, W y * F (y,z) ∂ν) ≤ W y * B
      rw [lintegral_const_mul _ (hslice y)]
      gcongr
      exact hinner y
    _ = _ := by rw [lintegral_mul_const _ hW, ← hY.lintegral_comp hW.aemeasurable]

/-- One real component of a Fourier step, with its N-dependent variance budget.
The multiplier m can be either trigonometric component of a past-measurable phase. -/
theorem fourier_mesh_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d N ρ₀} (hN : 0 < N) (D : Drivers d N P ρ₀)
    (s Δ : ℝ≥0) (u : ℕ → Iic s) (ζ : Space d) (m : Past d N → Fin N → ℝ)
    (hm : Measurable m) (hm1 : ∀ y j, |m y j| ≤ 1) (W : Past d N → ℝ≥0∞)
    (hW : Measurable W) (t : ℝ) :
    (∫⁻ ω, W (pastAt D u ω) * ENNReal.ofReal (Real.exp (t * ∑ ik : Fin N × Fin d,
      ((N : ℝ)⁻¹ * m (pastAt D u ω) ik.1 * ζ ik.2) *
        (D.motion ik.1 (s+Δ) ω ik.2 - D.motion ik.1 s ω ik.2))) ∂P)
      ≤ (∫⁻ ω, W (pastAt D u ω) ∂P) *
        ENNReal.ofReal (Real.exp ((‖ζ‖^2 / N) * Δ * t^2 / 2)) := by
  let a (y : Past d N) (ik : Fin N × Fin d) := (N : ℝ)⁻¹ * m y ik.1 * ζ ik.2
  have ha : Measurable a := .of_eval fun ik =>
    ((measurable_const.mul ((measurable_pi_apply ik.1).comp hm)).mul_const (ζ ik.2))
  apply predictable_exponential_step D s Δ u a ha _ _ W hW t
  intro y
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _j : Fin N, ∑ k : Fin d, (N : ℝ)⁻¹^2 * (ζ k)^2 := by
      gcongr with j _ k _
      change ((N : ℝ)⁻¹ * m y j * ζ k)^2 ≤ _
      have hsq : (m y j)^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) (hm1 y j) 2
      simp only [mul_pow]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hsq (sq_nonneg _)).trans_eq (mul_one _)) (sq_nonneg _)
    _ = _ := by
      rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
      simp
      have hn : (N : ℝ) ≠ 0 := by positivity
      field_simp

end ParabolicKS
