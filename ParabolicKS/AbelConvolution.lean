module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section
noncomputable section
open Real MeasureTheory Set

namespace ParabolicKS

/-- Composition of the two order-one-half Volterra kernels in Section 4. -/
theorem abel_convolution {s t : ℝ} (hst : s<t) :
    (∫ r in s..t, (sqrt (t-r))⁻¹*(sqrt (r-s))⁻¹) = π := by
  let a := t-s
  have ha : 0<a := sub_pos.mpr hst
  have hb : Complex.betaIntegral (1/2) (1/2)=(π:ℂ) := by
    rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by norm_num) (by norm_num),
      add_halves,Complex.Gamma_one,div_one]
    have hg : Complex.Gamma (1/2)=(sqrt π:ℂ) := by
      rw [← Real.Gamma_one_half_eq,← Complex.Gamma_ofReal]; norm_num
    rw [hg,← Complex.ofReal_mul,mul_self_sqrt pi_pos.le]
  have H := Complex.betaIntegral_scaled (1/2) (1/2) ha
  rw [hb,add_halves,sub_self,Complex.cpow_zero,one_mul] at H
  have hpow (x : ℝ) (hx : 0≤x) :
      (x:ℂ)^((1/2:ℂ)-1)=((sqrt x)⁻¹:ℝ) := by
    have e : (1/2:ℂ)-1=((-(1/2):ℝ):ℂ) := by norm_num
    rw [e,← Complex.ofReal_cpow hx,Real.rpow_neg hx,← sqrt_eq_rpow]
  have H' : (∫ x in (0:ℝ)..a, (sqrt (a-x))⁻¹*(sqrt x)⁻¹) = π := by
    apply Complex.ofReal_injective
    rw [← intervalIntegral.integral_ofReal,← H]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le ha.le] at hx
    dsimp only
    rw [← Complex.ofReal_sub,hpow _ hx.1,hpow _ (sub_nonneg.mpr hx.2),Complex.ofReal_mul,mul_comm]
  have hshift := intervalIntegral.integral_comp_add_right (a := 0) (b := a)
    (fun r : ℝ => (sqrt (t-r))⁻¹*(sqrt (r-s))⁻¹) s
  rw [zero_add,show a+s=t from sub_add_cancel _ _] at hshift
  rw [← hshift,← H']
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only [a]
  rw [add_sub_cancel_right,show t-(x+s)=t-s-x by ring]

end ParabolicKS
