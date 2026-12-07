module

public import ParabolicKS.HistoryBounds
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter

namespace ParabolicKS

def halfKernel (u : ℝ) := u^(-(1/2:ℝ))

theorem halfKernel_inv_sqrt {u : ℝ} (hu : 0 ≤ u) : halfKernel u = (sqrt u)⁻¹ := by
  rw [halfKernel,Real.rpow_neg hu,sqrt_eq_rpow]

theorem halfKernel_intervalIntegrable (t a b : ℝ) :
    IntervalIntegrable (fun r => halfKernel (t-r)) volume a b := by
  have h : IntervalIntegrable halfKernel volume (t-a) (t-b) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : -1 < -(1/2:ℝ))
  simpa only [sub_sub_cancel] using h.comp_sub_left t

theorem halfKernel_mass {a t : ℝ} (_ha : a ≤ t) :
    (∫ r in a..t, halfKernel (t-r)) = 2*sqrt (t-a) := by
  rw [intervalIntegral.integral_comp_sub_left halfKernel, sub_self]
  unfold halfKernel
  rw [integral_rpow (Or.inl (by norm_num : -1 < -(1/2:ℝ)))]
  norm_num [show -(1/2:ℝ)+1=1/2 by ring, ← sqrt_eq_rpow]
  ring

theorem weighted_halfKernel_mass {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    (∫ r in (0:ℝ)..t, halfKernel (t-r)*exp (-(a*(t-r)))) ≤ sqrt (1/a)*Gamma (1/2) := by
  let g (u : ℝ) := halfKernel u*exp (-(a*u))
  have he : (∫ u in Ioi (0:ℝ), g u) = sqrt (1/a)*Gamma (1/2) := by
    simpa only [g,halfKernel,show (1/2:ℝ)-1= -(1/2) by ring, sqrt_eq_rpow] using
      integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0:ℝ)<1/2) ha
  have hi : IntegrableOn g (Ioi 0) := by
    by_contra hn
    rw [integral_undef hn] at he
    exact (ne_of_gt (mul_pos (sqrt_pos.2 (by positivity)) (Gamma_pos_of_pos (by norm_num)))).symm he
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] g := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with u hu
    exact mul_nonneg (Real.rpow_nonneg hu.le _) (exp_pos _).le
  change (∫ r in (0:ℝ)..t, g (t-r)) ≤ _
  rw [intervalIntegral.integral_comp_sub_left g,sub_self,sub_zero,intervalIntegral.integral_of_le ht,← he]
  exact setIntegral_mono_set hi hn (Eventually.of_forall (fun _ hu => hu.1))

/-- Local Volterra bound in an exponentially weighted supremum norm. The gain
Γ(1/2)/√a is uniform over the upper integration limit. -/
theorem halfKernel_weighted_estimate {a t K : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (hK : 0 ≤ K)
    {f : ℝ → ℝ} (hI : IntervalIntegrable (fun r => halfKernel (t-r)*f r) volume 0 t)
    (hf : ∀ r ∈ Ioo 0 t, f r ≤ K*exp (a*r)) :
    exp (-(a*t))*(∫ r in (0:ℝ)..t, halfKernel (t-r)*f r) ≤ K*(sqrt (1/a)*Gamma (1/2)) := by
  have hw : Continuous (fun r : ℝ => exp (-(a*(t-r)))) := by fun_prop
  have hj : IntervalIntegrable (fun r => halfKernel (t-r)*exp (-(a*(t-r)))) volume 0 t :=
    (halfKernel_intervalIntegrable t 0 t).mul_continuousOn hw.continuousOn
  rw [← intervalIntegral.integral_const_mul]
  calc
    _ ≤ ∫ r in (0:ℝ)..t, K*(halfKernel (t-r)*exp (-(a*(t-r)))) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo ht (hI.const_mul _) (hj.const_mul _)
      intro r hr
      have hpos : 0 ≤ halfKernel (t-r) := rpow_nonneg (sub_nonneg.mpr hr.2.le) _
      calc
        _ ≤ exp (-(a*t))*(halfKernel (t-r)*(K*exp (a*r))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hf r hr) hpos) (exp_pos _).le
        _ = _ := by
          rw [show -(a*(t-r))= -(a*t)+a*r by ring,exp_add]; ring
    _ ≤ _ := by rw [intervalIntegral.integral_const_mul]; exact mul_le_mul_of_nonneg_left (weighted_halfKernel_mass ha ht) hK

end ParabolicKS
