module

public import ParabolicKS.HeatInversion
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal

namespace ParabolicKS

def frequencyWeight {d : ℕ} (h : ℝ) (ζ : Space d) := heatMultiplier h ζ*(1+‖ζ‖)

theorem frequencyWeight_pos {d : ℕ} (h : ℝ) (ζ : Space d) : 0 < frequencyWeight h ζ :=
  mul_pos (exp_pos _) (by positivity)

theorem measurable_frequencyWeight (d : ℕ) (h : ℝ) : Measurable (frequencyWeight (d := d) h) := by
  unfold frequencyWeight heatMultiplier; fun_prop

def frequencyMeasure (d : ℕ) (h : ℝ) : Measure (Space d) :=
  volume.withDensity (fun ζ => ENNReal.ofReal (frequencyWeight h ζ))

instance (d : ℕ) (h : ℝ) : SFinite (frequencyMeasure d h) := by unfold frequencyMeasure; infer_instance

def frequencyMassConstant (d : ℕ) := π^((d:ℝ)/2) + sqrt 2*(2*π)^((d:ℝ)/2)

theorem frequencyMeasure_mass (d : ℕ) {h : ℝ} (hh : 0 < h) (h₁ : h ≤ 1) :
    frequencyMeasure d h univ ≤ ENNReal.ofReal (frequencyMassConstant d*h^(-((d:ℝ)+1)/2)) := by
  let q := (d:ℝ)/2
  let m := -((d:ℝ)+1)/2
  have hmass := heatMultiplier_mass d hh
  have hrad := heatMultiplier_first_moment (d := d) hh
  have he (ζ : Space d) : frequencyWeight h ζ = heatMultiplier h ζ + heatMultiplier h ζ*‖ζ‖ := by
    unfold frequencyWeight; ring
  have hI : Integrable (frequencyWeight (d := d) h) := by
    exact ((integrable_heatMultiplier d hh).add hrad.1).congr (ae_of_all _ (fun ζ => (he ζ).symm))
  rw [frequencyMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (fun ζ => (frequencyWeight_pos h ζ).le))]
  apply ENNReal.ofReal_le_ofReal
  simp_rw [he]
  rw [integral_add (integrable_heatMultiplier d hh) hrad.1,hmass]
  have hpow (z : ℝ) (hz : 0 ≤ z) : (z/h)^q = z^q*h^(-q) := by
    rw [Real.div_rpow hz hh.le,Real.rpow_neg hh.le,div_eq_mul_inv]
  have hzero : (π/h)^q ≤ π^q*h^m := by
    rw [hpow _ pi_pos.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh h₁
      (by dsimp [m,q]; linarith)) (by positivity)
  have hone : (sqrt (h/2))⁻¹ * (π/(h/2))^q = sqrt 2*(2*π)^q*h^m := by
    rw [sqrt_div hh.le, inv_div, show π/(h/2)=2*π/h by ring,
      hpow _ (by positivity),sqrt_eq_rpow h, div_eq_mul_inv, ← Real.rpow_neg hh.le]
    calc
      _ = (sqrt 2*(2*π)^q)*(h^(-(1/2:ℝ))*h^(-q)) := by ring
      _ = _ := by rw [← Real.rpow_add hh]; congr 2; dsimp [m,q]; ring
  change _ ≤ (π^q+sqrt 2*(2*π)^q)*h^m
  rw [add_mul]
  exact add_le_add hzero (hrad.2.trans_eq hone)

end ParabolicKS
