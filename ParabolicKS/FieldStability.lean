module

public import ParabolicKS.DensityError
public import ParabolicKS.HistoryFields
public import ParabolicKS.StoppedVolterra

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter

namespace ParabolicKS

theorem intervalIntegrable_densityError_kernel {d N T χ R h} (c : Continuum d T χ R)
    (hN : 0 < N) (hh : 0 < h) (X : Fin N → Path d T) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ T) (t : ℝ) :
    IntervalIntegrable (fun r => halfKernel (t-r)*densityError c h X r) volume a b := by
  have hc : ContinuousOn (densityError c h X) (Icc 0 T) := continuousOn_iff_continuous_domRestrict.mpr
    (continuous_densityError c hN hh X)
  exact (halfKernel_intervalIntegrable t a b).mul_continuousOn (hc.mono (by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha hb))

theorem retained_history_bound {d N T χ R h} (c : Continuum d T χ R) (hN : 0 < N)
    (hh : 0 < h) (X : Fin N → Path d T) {r t : ℝ} (hr : r ∈ Icc 0 T) (hlag : 2*h ≤ t-r)
    (x : Space d) :
    ‖cloudHistory X c.decay t x r-densityHistory c t x r‖ ≤
      2*gradientMassConstant d*(halfKernel (t-r)*densityError c h X r) := by
  let D := densityError c h X r
  let μ := cloudLaw (fun i => atTime (X i) r)
  let ν := densityLaw (c.density r)
  let : IsProbabilityMeasure ν := densityLaw_prob c hr
  have hD : 0 ≤ D := (densityError_spec c hN hh X hr).2.1
  have hu : 0 < (t-r)-h := by linarith
  have ht : 0 < t-r := by linarith
  have hG : 0 ≤ gradientMassConstant d := by unfold gradientMassConstant; positivity
  have he (z : Space d) : |smoothMeasure h μ z-smoothMeasure h ν z| ≤ D := by
    rw [show smoothMeasure h μ z=smoothedCloud h X r z from smoothMeasure_cloud h X r z,
      show smoothMeasure h ν z=evolve h (c.density r) z from smoothMeasure_density c hr hh.ne' z]
    exact (densityError_spec c hN hh X hr).1 z
  have H := smoothed_history_difference μ ν hu hh hD he x
  rw [sub_add_cancel] at H
  have hs : sqrt (t-r) ≤ 2*sqrt ((t-r)-h) := by
    nlinarith [sq_sqrt ht.le,sq_sqrt hu.le,sqrt_nonneg (t-r),sqrt_nonneg ((t-r)-h),
      sq_nonneg (sqrt (t-r)-2*sqrt ((t-r)-h))]
  have hc : gradientMassConstant d/sqrt ((t-r)-h) ≤ 2*gradientMassConstant d*halfKernel (t-r) := by
    rw [halfKernel_inv_sqrt ht.le, ← div_eq_mul_inv,div_le_div_iff₀ (sqrt_pos.2 hu) (sqrt_pos.2 ht)]
    nlinarith [mul_le_mul_of_nonneg_left hs hG]
  have hw : exp (-c.decay*(t-r)) ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith [c.decay_nonneg]) ht.le)
  unfold cloudHistory densityHistory
  rw [← densityLaw_integral c hr,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  exact ((mul_le_of_le_one_left (norm_nonneg _) hw).trans H).trans
    ((mul_le_mul_of_nonneg_right hc hD).trans_eq (by ring))

theorem commonDrift_stability {d N T χ R h} (c : Continuum d T χ R) (hN : 0 < N) (hχ : 0 ≤ χ)
    (hh : 0 < h) (X : Fin N → Path d T) (t : Time T) (x : Space d) :
    ‖commonDrift c (2*h) X t.val x-c.drift t.val x‖ ≤ 2*χ*gradientMassConstant d*
      (R*sqrt (2*h)+volterraHalf (densityError c h X) t.val) := by
  let a := max (t.val-2*h) 0
  let U := cloudHistory X c.decay t.val x
  let V := densityHistory c t.val x
  let G := gradientMassConstant d
  let D := densityError c h X
  have hG : 0 ≤ G := by dsimp [G,gradientMassConstant]; positivity
  have hR := (densityLaw_bounds c t.prop).1
  have ha : 0 ≤ a := le_max_right _ _
  have hat : a ≤ t.val := max_le (by linarith) t.prop.1
  have hI : IntervalIntegrable U volume 0 a := cloudHistory_intervalIntegrable c.decay_nonneg (by positivity : 0 < 2*h) X x
  have hJ : IntervalIntegrable V volume 0 a := densityHistory_intervalIntegrable c le_rfl ha hat t.prop.2 x
  have hJ' : IntervalIntegrable V volume a t.val := densityHistory_intervalIntegrable c ha hat le_rfl t.prop.2 x
  have hD (r : ℝ) (hr : r ∈ Icc 0 T) : 0 ≤ D r := (densityError_spec c hN hh X hr).2.1
  have hraw := commonDrift_eq (by positivity : 0 < 2*h) c X t.val x
  have htrue := c.history t.val t.prop x
  change c.drift t.val x = _+χ • ∫ r in (0:ℝ)..t.val, V r at htrue
  have hdif : commonDrift c (2*h) X t.val x-c.drift t.val x =
      χ • ((∫ r in (0:ℝ)..a,U r-V r)-(∫ r in a..t.val,V r)) := by
    rw [hraw,htrue, ← intervalIntegral.integral_add_adjacent_intervals hJ hJ',
      intervalIntegral.integral_sub hI hJ, add_sub_add_left_eq_sub, ← smul_sub]
    congr 1
    change (∫ r in (0:ℝ)..a,U r) - ((∫ r in (0:ℝ)..a,V r) + (∫ r in a..t.val,V r)) = _
    abel
  have hi := intervalIntegrable_densityError_kernel c hN hh X le_rfl ha (hat.trans t.prop.2) t.val
  have hiall := intervalIntegrable_densityError_kernel c hN hh X le_rfl t.prop.1 t.prop.2 t.val
  have hret : ‖∫ r in (0:ℝ)..a,U r-V r‖ ≤ 2*G*volterraHalf D t.val := by
    have hpt (r : ℝ) (hr : r ∈ Ioc 0 a) : ‖U r-V r‖ ≤ 2*G*(halfKernel (t.val-r)*D r) := by
      have hcut : 0 ≤ t.val-2*h := by
        by_contra! h
        have he : a=0 := max_eq_right h.le
        linarith [hr.1,hr.2]
      have he : a=t.val-2*h := max_eq_left hcut
      exact retained_history_bound c hN hh X ⟨hr.1.le,hr.2.trans (hat.trans t.prop.2)⟩ (by linarith [hr.2]) x
    have H := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) ha (f := fun r => U r-V r)
      (ae_of_all _ hpt) (hi.const_mul (2*G))
    rw [intervalIntegral.integral_const_mul] at H
    apply H.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply intervalIntegral.integral_mono_interval le_rfl ha hat _ hiall
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with r hr
    exact mul_nonneg (rpow_nonneg (sub_nonneg.mpr hr.2) _) (hD r ⟨hr.1.le,hr.2.trans t.prop.2⟩)
  have hrecent : ‖∫ r in a..t.val, V r‖ ≤ 2*G*R*sqrt (2*h) := by
    have hpt : ∀ᵐ r ∂(volume : Measure ℝ), r ∈ Ioc a t.val → ‖V r‖ ≤ G*R*halfKernel (t.val-r) := by
      filter_upwards [(volume : Measure ℝ).ae_ne t.val] with r hr hrr
      exact densityHistory_bound c ⟨ha.trans hrr.1.le,hrr.2.trans t.prop.2⟩ (lt_of_le_of_ne hrr.2 hr) x
    have H := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hat (f := V) hpt
      ((halfKernel_intervalIntegrable t.val a t.val).const_mul (G*R))
    rw [intervalIntegral.integral_const_mul,halfKernel_mass hat] at H
    have hs := Real.sqrt_le_sqrt (show t.val-a ≤ 2*h by dsimp [a]; linarith [le_max_left (t.val-2*h) 0])
    nlinarith [mul_le_mul_of_nonneg_left hs (mul_nonneg hG hR)]
  rw [hdif,norm_smul,Real.norm_eq_abs,abs_of_nonneg hχ]
  exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hret hrecent)) hχ).trans_eq (by dsimp [G,D]; ring)

end ParabolicKS
