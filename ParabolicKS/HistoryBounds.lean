module

public import ParabolicKS.HeatBounds
public import ParabolicKS.Dynamics
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
noncomputable section
open MeasureTheory Real Set

namespace ParabolicKS

theorem measurable_atTime {d T} (z : Path d T) : Measurable (atTime z) := by
  apply measurable_of_restrict_of_restrict_compl (s := Icc 0 T) measurableSet_Icc
  · rw [show (Icc 0 T).domRestrict (atTime z) = z from
      funext (fun r => by simp [Set.domRestrict,atTime,r.property])]
    exact z.continuous.measurable
  · rw [show (Icc 0 T)ᶜ.domRestrict (atTime z) = fun _ => 0 from funext (fun r => by
      simp [Set.domRestrict,atTime,show r.val ∉ Icc 0 T from r.property])]
    exact measurable_const

private theorem lag_integrable {ε t a : ℝ} (hε : 0 < ε) (ht : ε ≤ t) :
    IntervalIntegrable (fun r : ℝ => (t-r)^a) volume 0 (t-ε) := by
  apply ContinuousOn.intervalIntegrable
  apply (continuous_const.sub continuous_id).continuousOn.rpow_const
  intro r hr
  rw [uIcc_of_le (sub_nonneg.mpr ht)] at hr
  left
  change t-r ≠ 0
  linarith [hr.2]

/-- Integrating a negative power only over the retained part of the history. -/
theorem integral_cutoff_power_le {a t ε : ℝ} (ha : a < -1) (hε : 0 < ε) (ht : ε ≤ t) :
    (∫ r in (0:ℝ)..t-ε, (t-r)^a) ≤ ε^(a+1)/(-(a+1)) := by
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ => u^a), sub_sub_cancel, sub_zero]
  have hzero : (0:ℝ) ∉ Set.uIcc ε t := by rw [uIcc_of_le ht]; exact fun h => (not_le.mpr hε) h.1
  rw [integral_rpow (Or.inr ⟨ha.ne,hzero⟩)]
  have hden : 0 < -(a+1) := by linarith
  rw [show (t^(a+1)-ε^(a+1))/(a+1) = (ε^(a+1)-t^(a+1))/(-(a+1)) by
    rw [div_neg,← neg_div,neg_sub]]
  exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg (hε.le.trans ht) _)) hden.le

def historyIntegrand {d T} (decay t : ℝ) (z : Path d T) (x : Space d) (r : ℝ) :=
  exp (-decay*(t-r)) • gradHeat d (t-r) (x-atTime z r)

private theorem historyIntegrand_size {d T} {decay t r : ℝ} (hdecay : 0 ≤ decay) (hr : 0 < t-r)
    (z : Path d T) (x : Space d) :
    ‖historyIntegrand decay t z x r‖ ≤ (4*π)^(-(d:ℝ)/2)*(t-r)^(-((d:ℝ)+1)/2) := by
  rw [historyIntegrand,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr (by nlinarith))).trans
    (gradHeat_size_power d hr _)

theorem historyIntegrand_integrable {d T} {decay t ε : ℝ} (hdecay : 0 ≤ decay)
    (hε : 0 < ε) (ht : ε ≤ t) (z : Path d T) (x : Space d) :
    IntervalIntegrable (historyIntegrand decay t z x) volume 0 (t-ε) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (sub_nonneg.mpr ht)]
  have hm := measurable_atTime z
  have hme : Measurable (historyIntegrand decay t z x) := by
    unfold historyIntegrand gradHeat heat
    fun_prop
  have hb := ((lag_integrable (a := -((d:ℝ)+1)/2) hε ht).1).const_mul ((4*π)^(-(d:ℝ)/2))
  apply hb.mono' hme.aestronglyMeasurable
  refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun r hr => ?_)
  exact historyIntegrand_size hdecay (by linarith [hr.2]) z x

/-- (2.6), uniform in the trajectory, receiver, observation time and degradation rate. -/
theorem source_size {d : ℕ} (hd : 2 ≤ d) {T χ decay ε : ℝ} (hχ : 0 ≤ χ) (hdecay : 0 ≤ decay)
    (hε : 0 < ε) (z : Path d T) (t : ℝ) (x : Space d) :
    ‖source χ decay ε z t x‖ ≤
      χ*(4*π)^(-(d:ℝ)/2) * (ε^(-((d:ℝ)-1)/2)/(((d:ℝ)-1)/2)) := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  by_cases ht : t ≤ ε
  · rw [source_eq_zero_of_le ht,norm_zero]
    have : 0 < ((d:ℝ)-1)/2 := by linarith
    positivity
  let a := -((d:ℝ)+1)/2
  have ha : a < -1 := by dsimp [a]; linarith
  have H := intervalIntegral.norm_integral_le_of_norm_le (sub_nonneg.mpr (le_of_not_ge ht))
    (f := historyIntegrand decay t z x) (g := fun r => (4*π)^(-(d:ℝ)/2)*(t-r)^a)
    (ae_of_all _ fun r hr => historyIntegrand_size hdecay (by linarith [hr.2]) z x)
    ((lag_integrable hε (le_of_not_ge ht)).const_mul _)
  rw [intervalIntegral.integral_const_mul] at H
  rw [source, max_eq_left (sub_nonneg.mpr (le_of_not_ge ht)), norm_smul,Real.norm_eq_abs,abs_of_nonneg hχ]
  have h := H.trans (mul_le_mul_of_nonneg_left (integral_cutoff_power_le ha hε (le_of_not_ge ht)) (by positivity))
  have ha1 : a+1 = -((d:ℝ)-1)/2 := by dsimp [a]; ring
  rw [ha1,show -(-((d:ℝ)-1)/2) = ((d:ℝ)-1)/2 by ring] at h
  simpa only [mul_assoc,historyIntegrand] using mul_le_mul_of_nonneg_left h hχ

/-- The source branch uses only the history through t-ε; the receiver is evaluated at t. -/
theorem source_lipschitz {d : ℕ} (hd : 0 < d) {T χ decay ε : ℝ} (hχ : 0 ≤ χ)
    (hdecay : 0 ≤ decay) (hε : 0 < ε) (z z' : Path d T) (t : ℝ) (x x' : Space d)
    {A : ℝ} (hA : 0 ≤ A) (hz : ∀ r ∈ Ioc 0 (t-ε), ‖atTime z r-atTime z' r‖ ≤ A) :
    ‖source χ decay ε z t x-source χ decay ε z' t x'‖ ≤
      (χ*(3/2*(4*π)^(-(d:ℝ)/2))*(ε^(-(d:ℝ)/2)/((d:ℝ)/2)))*(‖x-x'‖+A) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  by_cases hshort : t ≤ ε
  · rw [source_eq_zero_of_le hshort,source_eq_zero_of_le hshort,sub_self,norm_zero]
    positivity
  have ht := le_of_not_ge hshort
  let a := -((d:ℝ)+2)/2
  let K := 3/2*(4*π)^(-(d:ℝ)/2)
  let B := ‖x-x'‖+A
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have ha : a < -1 := by dsimp [a]; linarith
  have hpt (r : ℝ) (hr : r ∈ Ioc 0 (t-ε)) :
      ‖historyIntegrand decay t z x r-historyIntegrand decay t z' x' r‖ ≤ (K*B)*(t-r)^a := by
    have hu : 0 < t-r := by linarith [hr.2]
    rw [historyIntegrand,historyIntegrand,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr (by nlinarith))).trans ?_
    refine (gradHeat_slope_power d hu _ _).trans ?_
    have hdist : ‖(x-atTime z r)-(x'-atTime z' r)‖ ≤ B := by
      rw [show (x-atTime z r)-(x'-atTime z' r) = (x-x')-(atTime z r-atTime z' r) by abel]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (hz r hr))
    change (K*(t-r)^a)*_ ≤ _
    exact (mul_le_mul_of_nonneg_left hdist (mul_nonneg hK (Real.rpow_nonneg hu.le _))).trans_eq (by ring)
  have H := intervalIntegral.norm_integral_le_of_norm_le (sub_nonneg.mpr ht)
    (ae_of_all _ hpt) ((lag_integrable hε ht).const_mul (K*B))
  rw [intervalIntegral.integral_const_mul] at H
  have h := H.trans (mul_le_mul_of_nonneg_left (integral_cutoff_power_le ha hε ht) (mul_nonneg hK hB))
  rw [show a+1 = -(d:ℝ)/2 by dsimp [a]; ring,show -(-(d:ℝ)/2) = (d:ℝ)/2 by ring] at h
  change ‖χ • (∫ r in (0:ℝ)..max (t-ε) 0, historyIntegrand decay t z x r) -
    χ • (∫ r in (0:ℝ)..max (t-ε) 0, historyIntegrand decay t z' x' r)‖ ≤ _
  rw [max_eq_left (sub_nonneg.mpr ht), ← smul_sub, ← intervalIntegral.integral_sub
    (historyIntegrand_integrable hdecay hε ht z x) (historyIntegrand_integrable hdecay hε ht z' x'),
    norm_smul,Real.norm_eq_abs,abs_of_nonneg hχ]
  exact (mul_le_mul_of_nonneg_left h hχ).trans_eq (by dsimp only [K,B]; ring)

end ParabolicKS
