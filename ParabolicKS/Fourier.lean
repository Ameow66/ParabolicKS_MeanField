module

public import ParabolicKS.Model
public import Mathlib.Probability.Moments.SubGaussian

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace NNReal

namespace ParabolicKS

/-- Fixed frequency in Lemma 3.1. Applies to both real and imaginary parts of the
empirical characteristic function by choosing cos or sin of the Fourier phase. -/
theorem centered_initial_subgaussian {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ρ₀} (D : Drivers d N P ρ₀)
    (f : Space d → ℝ) (hf : Measurable f) (hb : ∀ x, f x ∈ Icc (-1) 1) :
    HasSubgaussianMGF (fun ω => (N : ℝ)⁻¹ * ∑ i, (f (D.initial i ω) - ∫ v, f (D.initial i v) ∂P))
      (N : ℝ≥0)⁻¹ P := by
  let g (i : Fin N) (x : Space d) := f x - ∫ v, f (D.initial i v) ∂P
  have hg (i : Fin N) : Measurable (g i) := hf.sub_const _
  have hi := D.initial_indep.comp g hg
  have hsub (i : Fin N) : HasSubgaussianMGF (fun ω => g i (D.initial i ω)) 1 P := by
    have h := hasSubgaussianMGF_of_mem_Icc (hf.comp_aemeasurable (D.initial_law i).aemeasurable)
      (ae_of_all P (fun ω => hb (D.initial i ω)))
    convert h using 1
    · rfl
    · apply NNReal.eq
      norm_num [Real.norm_eq_abs]
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun (s := Finset.univ) hi
    (fun i _ => hsub i)
  convert hsum.const_mul (N : ℝ)⁻¹ using 1
  · rfl
  · apply NNReal.eq
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      NNReal.coe_inv, NNReal.coe_natCast]
    change (N : ℝ)⁻¹ = (N : ℝ)⁻¹ ^ 2 * N
    by_cases h : (N : ℝ) = 0
    · simp [h]
    · field_simp

/-- The sum of squares of the real and imaginary Brownian integrands in (3.8)
at one time, before stochastic integration. Valid for arbitrary particle positions. -/
theorem frequency_integrand_energy {d N : ℕ} (hN : 0 < N) (ζ : Space d)
    (X : Fin N → Space d) :
    (∑ j : Fin N, ∑ k : Fin d, (
      (((N : ℝ)⁻¹ * Real.cos (inner ℝ ζ (X j))) * ζ k)^2 +
      (((N : ℝ)⁻¹ * Real.sin (inner ℝ ζ (X j))) * ζ k)^2)) = ‖ζ‖^2 / N := by
  have hn : (N : ℝ) ≠ 0 := by positivity
  have hterm (j : Fin N) (k : Fin d) :
      (((N : ℝ)⁻¹ * Real.cos (inner ℝ ζ (X j))) * ζ k)^2 +
      (((N : ℝ)⁻¹ * Real.sin (inner ℝ ζ (X j))) * ζ k)^2 = (N : ℝ)⁻¹ ^ 2 * (ζ k)^2 := by
    linear_combination ((N : ℝ)⁻¹ ^ 2 * (ζ k)^2) * Real.sin_sq_add_cos_sq (inner ℝ ζ (X j))
  simp_rw [hterm]
  rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
  simp
  field_simp

def squaredWeight (a : ℝ) : ℝ≥0 := ⟨a^2, sq_nonneg a⟩

/-- A deterministic projection of one mesh increment, derived from the law of the
physical drivers. Random predictable coefficients require conditioning on the past. -/
theorem projected_increment_subgaussian {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ρ₀} (D : Drivers d N P ρ₀)
    (s t : ℝ≥0) (a : Fin N × Fin d → ℝ) :
    HasSubgaussianMGF (fun ω => ∑ ik : Fin N × Fin d,
      a ik * (D.motion ik.1 t ω ik.2 - D.motion ik.1 s ω ik.2))
      (∑ ik : Fin N × Fin d, squaredWeight (a ik) * nndist (t : ℝ) (s : ℝ)) P := by
  let g (ik : Fin N × Fin d) (w : ℝ≥0 → ℝ) := a ik * (w t - w s)
  have hg (ik : Fin N × Fin d) : Measurable (g ik) := by
    dsimp [g]
    fun_prop
  apply HasSubgaussianMGF.sum_of_iIndepFun (s := Finset.univ) (D.noise_indep.comp g hg)
  intro ik _
  let inc := fun ω => D.motion ik.1 t ω ik.2 - D.motion ik.1 s ω ik.2
  have hlaw : HasLaw inc (gaussianReal 0 (nndist (t : ℝ) (s : ℝ))) P :=
    (D.brownian ik.1 ik.2).toIsPreBrownianReal.hasLaw_sub t s
  have hinc : HasSubgaussianMGF inc (nndist (t : ℝ) (s : ℝ)) P := {
    integrable_exp_mul := fun u => hlaw.integrable_comp (integrable_exp_mul_gaussianReal u)
    mgf_le := fun u => by simp [mgf_gaussianReal hlaw] }
  exact hinc.const_mul (a ik)

end ParabolicKS
