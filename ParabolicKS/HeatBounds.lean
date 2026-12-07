module

public import ParabolicKS.Model
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
noncomputable section
open MeasureTheory Real Set

namespace ParabolicKS

theorem heat_pos (d : ℕ) {u : ℝ} (hu : 0 < u) (x : Space d) :
    0 < heat d u x := by unfold heat; positivity

theorem integral_heat (d : ℕ) {u : ℝ} (hu : 0 < u) :
    (∫ x, heat d u x) = 1 := by
  have he (x : Space d) : -(‖x‖^2)/(4*u) = -((4*u)⁻¹)*‖x‖^2 := by ring
  simp_rw [heat, he]
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity)]
  simp only [finrank_euclideanSpace_fin, div_inv_eq_mul]
  rw [show π*(4*u) = 4*π*u by ring, ← Real.rpow_add (by positivity)]
  rw [show -(d:ℝ)/2+(d:ℝ)/2 = 0 by ring, Real.rpow_zero]

theorem hasFDerivAt_heat (d : ℕ) (u : ℝ) (x : Space d) :
    HasFDerivAt (heat d u) ((-(heat d u x)/(2*u)) • innerSL ℝ x) x := by
  have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.neg.mul_const ((4*u)⁻¹)).exp.const_mul
    ((4*π*u)^(-(d:ℝ)/2))
  convert! h using 1
  ext y
  simp [heat,smul_eq_mul,div_eq_mul_inv]
  ring

private theorem gaussian_radius {r a : ℝ} (ha : 0 < a) :
    r*exp (-(r^2)/a) ≤ sqrt a := by
  have h : r/sqrt a ≤ exp (r^2/a) := by
    apply le_trans _ (add_one_le_exp _)
    rw [show r^2/a = (r/sqrt a)^2 by rw [div_pow,sq_sqrt ha.le]]
    nlinarith [sq_nonneg (r/sqrt a-1/2)]
  rw [neg_div,exp_neg]
  have hr := (div_le_iff₀ (sqrt_pos.2 ha)).mp h
  exact (mul_inv_le_iff₀ (exp_pos _)).2 (by simpa only [mul_comm] using hr)

theorem norm_gradHeat_le (d : ℕ) {u : ℝ} (hu : 0 < u) (x : Space d) :
    ‖gradHeat d u x‖ ≤ (4*π*u)^(-(d:ℝ)/2) / sqrt u := by
  let A := (4*π*u)^(-(d:ℝ)/2)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hs : sqrt (4*u) = 2*sqrt u := by rw [sqrt_mul (by norm_num), show sqrt 4 = 2 by
    exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)]
  have h := mul_le_mul_of_nonneg_left (gaussian_radius (r := ‖x‖)
    (show 0 < 4*u by positivity)) hA
  rw [hs] at h
  rw [gradHeat,norm_smul,Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos (heat_pos d hu _),
    abs_of_pos (by positivity : 0 < 2*u)]
  change (A*exp _/(2*u))*‖x‖ ≤ A/sqrt u
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (sqrt_pos.2 hu)]
  calc
    _ = (A*(‖x‖*exp (-(‖x‖^2)/(4*u))))*sqrt u := by ring
    _ ≤ (A*(2*sqrt u))*sqrt u := mul_le_mul_of_nonneg_right h (sqrt_nonneg _)
    _ = _ := by nlinarith only [sq_sqrt hu.le, congrArg (fun v => (2*A)*v) (sq_sqrt hu.le)]

theorem differentiable_gradHeat (d : ℕ) (u : ℝ) : Differentiable ℝ (gradHeat d u) := by
  intro x
  have h := (((hasFDerivAt_heat d u x).neg.mul_const ((2*u)⁻¹)).smul (hasFDerivAt_id x))
  apply (h.congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)).differentiableAt
  intro z
  simp [gradHeat,div_eq_mul_inv]

/-- Uniform spatial bound on the Hessian, before integrating over the time lag. -/
theorem norm_fderiv_gradHeat_le (d : ℕ) {u : ℝ} (hu : 0 < u) (x : Space d) :
    ‖fderiv ℝ (gradHeat d u) x‖ ≤ 3*(4*π*u)^(-(d:ℝ)/2)/(2*u) := by
  let A := (4*π*u)^(-(d:ℝ)/2)
  let q := ‖x‖^2/(4*u)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hlin : q*exp (-q) ≤ 1 := by
    rw [exp_neg]
    exact (mul_inv_le_iff₀ (exp_pos _)).2 (by linarith [add_one_le_exp q])
  have he := exp_le_one_iff.mpr (neg_nonpos.mpr hq)
  have hx : heat d u x = A*exp (-q) := by simp [heat,A,q,neg_div]
  have hc : ‖-(heat d u x)/(2*u)‖ = heat d u x/(2*u) := by
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (heat_pos d hu _), abs_of_pos (by positivity)]
  have h := ((hasFDerivAt_heat d u x).neg.mul_const ((2*u)⁻¹)).smul (hasFDerivAt_id x)
  have h' := h.congr_of_eventuallyEq (f₁ := gradHeat d u)
    (Filter.Eventually.of_forall (fun z => by simp [gradHeat,div_eq_mul_inv]))
  rw [h'.fderiv]
  refine (norm_add_le _ _).trans ?_
  simp only [Pi.neg_apply, id_eq, ← div_eq_mul_inv, norm_smul, hc,
    ContinuousLinearMap.norm_smulRight_apply, norm_neg, innerSL_apply_norm]
  have hi := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Space d)
  have h1 := mul_le_mul_of_nonneg_left hi (div_nonneg (heat_pos d hu x).le (by positivity : 0 ≤ 2*u))
  have h2 := mul_le_mul_of_nonneg_left hlin hA
  have h3 := mul_le_mul_of_nonneg_left he hA
  simp only [Real.norm_eq_abs, abs_inv, abs_of_pos (show 0 < 2*u by positivity), mul_one] at h1 ⊢
  rw [hx] at h1 ⊢
  change _ ≤ 3*A/(2*u)
  have h4 : A*exp (-q)*‖x‖^2 ≤ A*(4*u) := by
    dsimp only [q] at h2 ⊢
    field_simp [hu.ne'] at h2
    nlinarith
  field_simp [hu.ne']
  nlinarith only [h4, mul_le_mul_of_nonneg_left hi (show 0 ≤ 2*u*A*exp (-q) by positivity),
    mul_le_mul_of_nonneg_right h3 (show 0 ≤ 2*u by positivity)]

theorem gradHeat_lipschitz (d : ℕ) {u : ℝ} (hu : 0 < u) (x y : Space d) :
    ‖gradHeat d u x-gradHeat d u y‖ ≤ (3*(4*π*u)^(-(d:ℝ)/2)/(2*u))*‖x-y‖ :=
  (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => differentiable_gradHeat d u z) (fun z _ => norm_fderiv_gradHeat_le d hu z)
    (mem_univ y) (mem_univ x)

theorem integrable_heat (d : ℕ) {u : ℝ} (hu : 0 < u) : Integrable (heat d u) :=
  integrable_of_integral_eq_one (integral_heat d hu)

/-- The pointwise Gaussian comparison behind the flux commutator. -/
theorem radius_mul_heat_le (d : ℕ) {u : ℝ} (hu : 0 < u) (x : Space d) :
    ‖x‖ * heat d u x ≤ (sqrt 8 / (2:ℝ)^(-(d:ℝ)/2)) * sqrt u * heat d (2*u) x := by
  let k := (2:ℝ)^(-(d:ℝ)/2)
  let A := (4*π*u)^(-(d:ℝ)/2)
  let e := exp (-(‖x‖^2)/(8*u))
  have hk : 0 < k := by dsimp [k]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have h₁ : heat d u x = A*(e*e) := by
    dsimp [heat,A,e]
    rw [← exp_add]
    congr 2
    ring
  have h₂ : heat d (2*u) x = (k*A)*e := by
    dsimp [heat,k,A,e]
    rw [← Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) (by positivity)]
    congr 2 <;> ring
  have h := gaussian_radius (r := ‖x‖) (by positivity : 0 < 8*u)
  change ‖x‖*e ≤ sqrt (8*u) at h
  rw [sqrt_mul (by norm_num)] at h
  rw [h₁,h₂]
  change ‖x‖*(A*(e*e)) ≤ sqrt 8/k*sqrt u*(k*A*e)
  calc
    _ = (‖x‖*e)*(A*e) := by ring
    _ ≤ (sqrt 8*sqrt u)*(A*e) := mul_le_mul_of_nonneg_right h
      (mul_nonneg hA (exp_pos _).le)
    _ = _ := by field_simp

theorem norm_gradHeat_le_doubled_heat (d : ℕ) {u : ℝ} (hu : 0 < u) (x : Space d) :
    ‖gradHeat d u x‖ ≤ (sqrt 8/(2*(2:ℝ)^(-(d:ℝ)/2))/sqrt u)*heat d (2*u) x := by
  rw [gradHeat,norm_smul,Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos (heat_pos d hu _),
    abs_of_pos (by positivity : 0 < 2*u),div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc
    _ = ‖x‖*heat d u x := mul_comm _ _
    _ ≤ _ := radius_mul_heat_le d hu x
    _ = _ := by
      have hk : 0 < (2:ℝ)^(-(d:ℝ)/2) := by positivity
      field_simp [hk.ne', (sqrt_pos.2 hu).ne']
      ring_nf
      rw [sq_sqrt hu.le]

theorem gradHeat_integrable_norm_bound (d : ℕ) {u : ℝ} (hu : 0 < u) :
    Integrable (gradHeat d u) ∧
      (∫ x, ‖gradHeat d u x‖) ≤ sqrt 8/(2*(2:ℝ)^(-(d:ℝ)/2))/sqrt u := by
  let C := sqrt 8/(2*(2:ℝ)^(-(d:ℝ)/2))/sqrt u
  have hb := (integrable_heat d (by positivity : 0 < 2*u)).const_mul C
  have hi := hb.mono' (differentiable_gradHeat d u).continuous.aestronglyMeasurable
    (ae_of_all _ (norm_gradHeat_le_doubled_heat d hu))
  refine ⟨hi, ?_⟩
  have h := integral_mono hi.norm hb (norm_gradHeat_le_doubled_heat d hu)
  simpa only [integral_const_mul, integral_heat d (by positivity : 0 < 2*u), mul_one] using h

theorem gradHeat_size_power (d : ℕ) {u : ℝ} (hu : 0 < u) (x : Space d) :
    ‖gradHeat d u x‖ ≤ (4*π)^(-(d:ℝ)/2)*u^(-((d:ℝ)+1)/2) := by
  refine (norm_gradHeat_le d hu x).trans_eq ?_
  rw [Real.mul_rpow (by positivity) hu.le, sqrt_eq_rpow, div_eq_mul_inv,
    ← Real.rpow_neg hu.le, mul_assoc, ← Real.rpow_add hu]
  congr 2
  ring

theorem gradHeat_slope_power (d : ℕ) {u : ℝ} (hu : 0 < u) (x y : Space d) :
    ‖gradHeat d u x-gradHeat d u y‖ ≤
      (3/2*(4*π)^(-(d:ℝ)/2)*u^(-((d:ℝ)+2)/2))*‖x-y‖ := by
  refine (gradHeat_lipschitz d hu x y).trans_eq ?_
  rw [Real.mul_rpow (by positivity) hu.le,
    show -((d:ℝ)+2)/2 = -(d:ℝ)/2-1 by ring, Real.rpow_sub_one hu.ne']
  ring

end ParabolicKS
