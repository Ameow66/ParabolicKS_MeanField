module

public import ParabolicKS.HeatBounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology

namespace ParabolicKS

def diagonalKernel {d} (decay u : ℝ) (q : Space d) := exp (-decay*u)*‖gradHeat d u q‖

theorem scaled_diagonal_identity {d : ℕ} (decay : ℝ) {u : ℝ} (hu : 0<u) (z : Space d) :
    u*sqrt u*diagonalKernel decay u (sqrt u • z) =
      ((4*π)^(-(d:ℝ)/2)/2)*exp (-decay*u)*‖z‖*exp (-(‖z‖^2)/4)*u^(1-(d:ℝ)/2) := by
  have hnorm : ‖sqrt u • z‖ = sqrt u*‖z‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
  rw [diagonalKernel,gradHeat,norm_smul,Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos (heat_pos d hu _),
    abs_of_pos (by positivity : 0<2*u),heat,hnorm,mul_pow,sq_sqrt hu.le]
  rw [show -(u*‖z‖^2)/(4*u)=-(‖z‖^2)/4 by field_simp,Real.mul_rpow (by positivity) hu.le,
    show 1-(d:ℝ)/2=1+(-(d:ℝ)/2) by ring,Real.rpow_add hu,Real.rpow_one]
  field_simp
  ring_nf; rw [sq_sqrt hu.le]; ring

def annulusKernelConstant (d : ℕ) (T decay : ℝ) (m : ℕ) :=
  ((4*π)^(-(d:ℝ)/2)/2)*exp (-decay*T)*(1/(2*((m:ℝ)+1)))*exp (-(((m:ℝ)+2)^2)/4)

theorem annulusKernelConstant_pos (d : ℕ) (T decay : ℝ) (m : ℕ) : 0 < annulusKernelConstant d T decay m := by
  unfold annulusKernelConstant; positivity

theorem perturbed_lag_lower {d : ℕ} (hd : 2≤d) {T decay u : ℝ} (hdecay : 0≤decay) (hu : 0<u) (hu₁ : u≤1)
    (huT : u≤T) (m : ℕ) (q w : Space d) (hin : 1/((m:ℝ)+1) ≤ ‖w‖ ∧ ‖w‖ ≤ (m:ℝ)+1)
    (hnear : ‖(sqrt u)⁻¹ • q-w‖ ≤ 1/(2*((m:ℝ)+1))) :
    annulusKernelConstant d T decay m ≤ u*sqrt u*diagonalKernel decay u q := by
  let z := (sqrt u)⁻¹ • q
  have hz : sqrt u • z=q := by dsimp [z]; rw [smul_smul,mul_inv_cancel₀ (sqrt_pos.2 hu).ne',one_smul]
  let a := 1/(2*((m:ℝ)+1))
  have ha : 0≤a := by dsimp [a]; positivity
  have ha₁ : a≤1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hdouble : 2*a=1/((m:ℝ)+1) := by dsimp [a]; field_simp
  have hl : a≤‖z‖ := by
    have H := norm_sub_norm_le w z; rw [norm_sub_rev] at H
    change ‖z-w‖ ≤ a at hnear; linarith [hin.1]
  have hh : ‖z‖≤(m:ℝ)+2 := by
    have H := norm_sub_norm_le z w; change ‖z-w‖ ≤ a at hnear; linarith [hin.2]
  have htime := exp_le_exp.mpr (mul_le_mul_of_nonpos_left huT (neg_nonpos.mpr hdecay))
  have hexp : exp (-(((m:ℝ)+2)^2)/4) ≤ exp (-(‖z‖^2)/4) :=
    exp_le_exp.mpr (by nlinarith [sq_le_sq' (by linarith [norm_nonneg z] : -((m:ℝ)+2)≤‖z‖) hh])
  have hd' : (2:ℝ)≤d := by exact_mod_cast hd
  have hpow : 1 ≤ u^(1-(d:ℝ)/2) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu hu₁ (by linarith)
  rw [← hz,scaled_diagonal_identity _ hu]
  unfold annulusKernelConstant
  apply (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left htime (by positivity)) hl ha (by positivity))
    hexp (exp_pos _).le (by positivity)).trans
  exact le_mul_of_one_le_right (by positivity) hpow

/-- At any differentiation time of the absolutely continuous part, its normalized
backwards increment is arbitrarily small at all sufficiently short lags. -/
theorem drift_lag_small {d} {A : ℝ → Space d} {t : ℝ} {a : Space d} (hd : HasDerivAt A a t)
    {δ : ℝ} (hδ : 0<δ) : ∃ η : ℝ, 0<η ∧ ∀ u ∈ Ioc 0 η, ‖(sqrt u)⁻¹ • (A t-A (t-u))‖ ≤ δ := by
  obtain ⟨C,hC,H⟩ := hd.isBigO_sub.exists_pos
  obtain ⟨r,hr,hbound⟩ := Metric.eventually_nhds_iff.mp H.bound
  let s := δ/C
  have hs : 0<s := div_pos hδ hC
  refine ⟨min (r/2) (s^2),lt_min (half_pos hr) (sq_pos_of_pos hs),?_⟩
  intro u hu
  have hur := hu.2.trans (min_le_left _ _)
  have hus := hu.2.trans (min_le_right _ _)
  have hu' : dist (t-u) t < r := by rw [Real.dist_eq,sub_sub_cancel_left,abs_neg,abs_of_pos hu.1]; linarith
  have H' := hbound (y := t-u) hu'
  change ‖A (t-u)-A t‖ ≤ C*‖(t-u)-t‖ at H'
  rw [norm_sub_rev,Real.norm_eq_abs,sub_sub_cancel_left,abs_neg,abs_of_pos hu.1] at H'
  have hsu : sqrt u≤s := (sqrt_le_sqrt hus).trans_eq (sqrt_sq hs.le)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (sqrt_pos.2 hu.1)),inv_mul_eq_div,div_le_iff₀ (sqrt_pos.2 hu.1)]
  apply H'.trans
  have he : C*s=δ := by dsimp only [s]; field_simp
  nlinarith [mul_le_mul_of_nonneg_left hsu (mul_nonneg hC.le (sqrt_nonneg u)),
    show C*((sqrt u)^2)=C*u from congrArg (C*·) (sq_sqrt hu.1.le), congrArg (·*sqrt u) he]

end ParabolicKS
