module

public import ParabolicKS.Fourier

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace ParabolicKS

private theorem unit_subgaussian_abs_moment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} (h : HasSubgaussianMGF Y 1 P) (p : ℝ) (hp : 0 ≤ p) :
    Integrable (fun ω => |Y ω| ^ p) P ∧
      ∫ ω, |Y ω| ^ p ∂P ≤ 2 * Real.exp (p ^ 2 / 2) := by
  have hi := integrable_rpow_abs_of_integrable_exp_mul one_ne_zero
    (h.integrable_exp_mul 1) (h.integrable_exp_mul (-1)) hp
  refine ⟨hi, ?_⟩
  have hpt (x : ℝ) : |x|^p ≤ Real.exp (p*x) + Real.exp ((-p)*x) := by
    have hle : |x| ≤ Real.exp |x| := by linarith [Real.add_one_le_exp |x|]
    calc
      _ ≤ (Real.exp |x|)^p := Real.rpow_le_rpow (abs_nonneg _) hle hp
      _ = Real.exp (p*|x|) := by rw [← Real.exp_mul, mul_comm]
      _ ≤ _ := by
        by_cases hx : 0 ≤ x
        · rw [abs_of_nonneg hx]
          exact le_add_of_nonneg_right (Real.exp_pos _).le
        · rw [abs_of_neg (lt_of_not_ge hx), mul_neg, ← neg_mul]
          exact le_add_of_nonneg_left (Real.exp_pos _).le
  calc
    _ ≤ ∫ ω, Real.exp (p*Y ω) + Real.exp ((-p)*Y ω) ∂P :=
      integral_mono hi ((h.integrable_exp_mul p).add (h.integrable_exp_mul (-p))) (fun ω => hpt _)
    _ = mgf Y P p + mgf Y P (-p) :=
      integral_add (h.integrable_exp_mul p) (h.integrable_exp_mul (-p))
    _ ≤ _ := by
      have hsum := add_le_add (h.mgf_le p) (h.mgf_le (-p))
      simpa [two_mul] using hsum

/-- Fixed-frequency moment estimate of Section 3.2, in normalized form. The right side
depends on the real order only. Any bounded measurable observable in [-1,1] is allowed. -/
theorem initial_sqrtN_moment {d N : ℕ} (hN : 0 < N) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ρ₀} (D : Drivers d N P ρ₀)
    (f : Space d → ℝ) (hf : Measurable f) (hb : ∀ x, f x ∈ Icc (-1) 1)
    (p : ℝ) (hp : 0 ≤ p) :
    let Y := fun ω => Real.sqrt N *
      ((N : ℝ)⁻¹ * ∑ i, (f (D.initial i ω) - ∫ v, f (D.initial i v) ∂P))
    Integrable (fun ω => |Y ω| ^ p) P ∧ ∫ ω, |Y ω| ^ p ∂P ≤ 2 * Real.exp (p^2/2) := by
  have h := (centered_initial_subgaussian D f hf hb).const_mul (Real.sqrt N)
  have hc : squaredWeight (Real.sqrt N) * (N : ℝ≥0)⁻¹ = 1 := by
    apply NNReal.eq
    change (Real.sqrt (N : ℝ))^2 * (N : ℝ)⁻¹ = 1
    rw [Real.sq_sqrt (Nat.cast_nonneg N)]
    exact mul_inv_cancel₀ (by positivity)
  change HasSubgaussianMGF _ (squaredWeight (Real.sqrt N) * (N : ℝ≥0)⁻¹) P at h
  rw [hc] at h
  exact unit_subgaussian_abs_moment h p hp

end ParabolicKS
