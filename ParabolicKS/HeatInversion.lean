module

public import ParabolicKS.HeatBounds

@[expose] public section
noncomputable section
open MeasureTheory Real Set

namespace ParabolicKS

def heatMultiplier {d : ℕ} (h : ℝ) (ζ : Space d) := exp (-h*‖ζ‖^2)

/-- (2π)^{-d}, written in the normalization of the real Gaussian integral. -/
def inversionConstant (d : ℕ) := ((4*π^2)⁻¹)^((d:ℝ)/2)

theorem heatMultiplier_mass (d : ℕ) {h : ℝ} (hh : 0 < h) :
    (∫ ζ : Space d, heatMultiplier h ζ) = (π/h)^((d:ℝ)/2) := by
  simpa only [heatMultiplier,finrank_euclideanSpace_fin] using
    (GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Space d) hh)

theorem integrable_heatMultiplier (d : ℕ) {h : ℝ} (hh : 0 < h) :
    Integrable (heatMultiplier (d := d) h) := by
  by_contra hn
  have he := integral_undef hn
  rw [heatMultiplier_mass d hh] at he
  exact (ne_of_gt (rpow_pos_of_pos (div_pos pi_pos hh) _)) he

theorem heat_cosine_integral {d : ℕ} {h : ℝ} (hh : 0 < h) (x : Space d) :
    (∫ ζ, heatMultiplier h ζ * cos (inner ℝ x ζ)) =
      (π/h)^((d:ℝ)/2)*exp (-(‖x‖^2)/(4*h)) := by
  let F (ζ : Space d) := Complex.exp (-(h:ℂ)*(‖ζ‖:ℂ)^2 + Complex.I*(inner ℝ x ζ:ℝ))
  have hi : Integrable F := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (show 0 < (h:ℂ).re from hh) Complex.I x
  have hpoint (ζ : Space d) : (F ζ).re = heatMultiplier h ζ * cos (inner ℝ x ζ) := by
    simp [F,Complex.exp_re,heatMultiplier,Complex.mul_re,Complex.mul_im,← Complex.ofReal_pow]
  have he := GaussianFourier.integral_cexp_neg_mul_sq_norm_add
    (show 0 < (h:ℂ).re from hh) Complex.I x
  have hz : (∫ ζ, F ζ) = ((π/h)^((d:ℝ)/2)*exp (-(‖x‖^2)/(4*h)):ℝ) := by
    rw [he,finrank_euclideanSpace_fin]
    push_cast [Complex.ofReal_cpow (div_nonneg pi_pos.le hh.le)]
    simp
  simp_rw [← hpoint]
  change (∫ ζ, RCLike.re (F ζ)) = _
  rw [integral_re hi, hz]; rfl

/-- Pointwise Fourier inversion in the convention with phase x·ζ. -/
theorem heat_inversion {d : ℕ} {h : ℝ} (hh : 0 < h) (x : Space d) :
    heat d h x = inversionConstant d * ∫ ζ, heatMultiplier h ζ * cos (inner ℝ x ζ) := by
  rw [heat_cosine_integral hh, ← mul_assoc]
  unfold heat inversionConstant
  congr 1
  rw [← Real.mul_rpow (by positivity) (div_nonneg pi_pos.le hh.le)]
  rw [show (4*π^2)⁻¹*(π/h) = (4*π*h)⁻¹ by field_simp,
    Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
  congr 1
  ring

private theorem multiplier_radius {h : ℝ} (hh : 0 < h) (r : ℝ) :
    r*exp (-(h/2)*r^2) ≤ (sqrt (h/2))⁻¹ := by
  have hs : 0 < sqrt (h/2) := sqrt_pos.2 (by positivity)
  have hle : r*sqrt (h/2) ≤ exp ((h/2)*r^2) := by
    apply le_trans _ (add_one_le_exp _)
    nlinarith [sq_nonneg (r*sqrt (h/2)-1/2),sq_sqrt (show 0 ≤ h/2 by positivity),
      congrArg (fun y => r^2*y) (sq_sqrt (show 0 ≤ h/2 by positivity))]
  rw [neg_mul, exp_neg]
  apply (mul_inv_le_iff₀ (exp_pos _)).2
  simpa only [inv_mul_eq_div] using (le_div_iff₀ hs).2 hle

theorem heatMultiplier_first_moment {d : ℕ} {h : ℝ} (hh : 0 < h) :
    Integrable (fun ζ : Space d => heatMultiplier h ζ * ‖ζ‖) ∧
      (∫ ζ : Space d, heatMultiplier h ζ * ‖ζ‖) ≤
        (sqrt (h/2))⁻¹ * (π/(h/2))^((d:ℝ)/2) := by
  have hh' : 0 < h/2 := by positivity
  have hi := (integrable_heatMultiplier d hh').const_mul (sqrt (h/2))⁻¹
  have hl (ζ : Space d) : heatMultiplier h ζ * ‖ζ‖ ≤ (sqrt (h/2))⁻¹ * heatMultiplier (h/2) ζ := by
    have he : heatMultiplier h ζ = heatMultiplier (h/2) ζ * heatMultiplier (h/2) ζ := by
      unfold heatMultiplier; rw [← exp_add]; congr 1; ring
    rw [he]
    calc
      _ = (‖ζ‖*heatMultiplier (h/2) ζ)*heatMultiplier (h/2) ζ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (multiplier_radius hh _) (exp_pos _).le
  have hg : Integrable (fun ζ : Space d => heatMultiplier h ζ * ‖ζ‖) := by
    apply hi.mono' (by unfold heatMultiplier; fun_prop)
    apply ae_of_all
    intro ζ
    have hpos : 0 ≤ heatMultiplier h ζ := (exp_pos _).le
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hpos (norm_nonneg ζ))]
    exact hl ζ
  refine ⟨hg,(integral_mono hg hi hl).trans_eq ?_⟩
  rw [integral_const_mul,heatMultiplier_mass d hh']

end ParabolicKS
