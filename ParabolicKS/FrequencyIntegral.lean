module

public import ParabolicKS.HeatInversion
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal

namespace ParabolicKS

/-- Integrating a normalized Fourier coefficient against a finite frequency measure.
No independence between frequencies is assumed. The mass of the measure supplies the
entire deterministic size of the bound. -/
theorem frequency_integral_moment {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} [SFinite P] {ν : Measure Ξ} [SFinite ν] {H : Ω × Ξ → ℝ≥0∞}
    (hH : Measurable H) {p : ℝ} (hp : 1 < p) {C : ℝ≥0∞}
    (hm : ∀ ζ, ∫⁻ ω, (H (ω,ζ))^p ∂P ≤ C) :
    (∫⁻ ω, (∫⁻ ζ, H (ω,ζ) ∂ν)^p ∂P) ≤ C*(ν univ)^p := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  let q := Real.conjExponent p
  have hq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  let m := ν univ
  have hi (ω : Ω) : (∫⁻ ζ, H (ω,ζ) ∂ν)^p ≤ (∫⁻ ζ, (H (ω,ζ))^p ∂ν)*m^(p-1) := by
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hq
      (hH.comp ((measurable_const (a := ω)).prodMk measurable_id)).aemeasurable
      (measurable_const (a := (1:ℝ≥0∞))).aemeasurable
    change (∫⁻ ζ, H (ω,ζ)*1 ∂ν) ≤ (∫⁻ ζ, H (ω,ζ)^p ∂ν)^(1/p)*(∫⁻ _ : Ξ, (1:ℝ≥0∞)^q ∂ν)^(1/q) at h
    simp only [mul_one,ENNReal.one_rpow,lintegral_const,one_mul] at h
    have h' := ENNReal.rpow_le_rpow h hp₀.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp₀.ne', ENNReal.rpow_one, show 1/q*p=p-1 by
        rw [div_mul_eq_mul_div,one_mul,hq.div_conj_eq_sub_one]] at h'
    exact h'
  have hg : Measurable (fun ω => ∫⁻ ζ, H (ω,ζ)^p ∂ν) :=
    (hH.pow_const p).lintegral_prod_right'
  have hsw : (∫⁻ ω, ∫⁻ ζ, H (ω,ζ)^p ∂ν ∂P) = ∫⁻ ζ, ∫⁻ ω, H (ω,ζ)^p ∂P ∂ν :=
    lintegral_lintegral_swap (hH.pow_const p).aemeasurable
  calc
    _ ≤ ∫⁻ ω, (∫⁻ ζ, H (ω,ζ)^p ∂ν)*m^(p-1) ∂P := lintegral_mono hi
    _ = (∫⁻ ζ, ∫⁻ ω, H (ω,ζ)^p ∂P ∂ν)*m^(p-1) := by rw [lintegral_mul_const _ hg,hsw]
    _ ≤ (∫⁻ _ : Ξ, C ∂ν)*m^(p-1) := mul_le_mul_left (lintegral_mono hm) _
    _ = _ := by
      rw [lintegral_const,mul_assoc]
      change C*(m*m^(p-1))=C*m^p
      congr 1
      calc
        _ = m^(1:ℝ)*m^(p-1) := by rw [ENNReal.rpow_one]
        _ = m^(1+(p-1)) := (ENNReal.rpow_add_of_nonneg 1 (p-1) zero_le_one (by linarith)).symm
        _ = _ := by rw [show 1+(p-1)=p by ring]

end ParabolicKS
