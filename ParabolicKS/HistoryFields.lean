module

public import ParabolicKS.ContinuumMild

@[expose] public section
noncomputable section
open MeasureTheory Set Real

namespace ParabolicKS

def commonDrift {d N T χ R} (c : Continuum d T χ R) (ε : ℝ) (X : Fin N → Path d T)
    (t : ℝ) (x : Space d) :=
  initialDrift χ c.decay c.initialGradient t x + (N:ℝ)⁻¹ • ∑ j, source χ c.decay ε (X j) t x

def diagonalBound (d N : ℕ) (χ ε : ℝ) :=
  ((N:ℝ)-1)⁻¹*(2*(χ*(4*π)^(-(d:ℝ)/2)*(ε^(-((d:ℝ)-1)/2)/(((d:ℝ)-1)/2))))

theorem diagonalBound_nonneg {d N} (hd : 2 ≤ d) (hN : 2 ≤ N) {χ ε : ℝ} (hχ : 0 ≤ χ) (hε : 0 < ε) :
    0 ≤ diagonalBound d N χ ε := by
  have hd' : (2:ℝ)≤d := by exact_mod_cast hd
  have hn : (2:ℝ)≤N := by exact_mod_cast hN
  unfold diagonalBound; positivity [show 0<(N:ℝ)-1 by linarith,show 0<((d:ℝ)-1)/2 by linarith]

theorem individual_commonDrift {d N T χ R ε} (hd : 2 ≤ d) (hN : 2 ≤ N) (hχ : 0 ≤ χ) (hε : 0 < ε)
    (c : Continuum d T χ R) (mode : Convention) (X : Fin N → Path d T) (i : Fin N) (t : ℝ) (x : Space d) :
    ‖particleDrift c mode ε X i t x-commonDrift c ε X t x‖ ≤ diagonalBound d N χ ε := by
  let F j := source χ c.decay ε (X j) t x
  let H := χ*(4*π)^(-(d:ℝ)/2)*(ε^(-((d:ℝ)-1)/2)/(((d:ℝ)-1)/2))
  have hF (j : Fin N) : ‖F j‖ ≤ H := source_size hd hχ c.decay_nonneg hε (X j) t x
  change ‖(_+average mode i F)-(_+average .inclusive i F)‖ ≤ _
  rw [add_sub_add_left_eq_sub]
  cases mode with
  | inclusive => simpa only [sub_self,norm_zero] using diagonalBound_nonneg hd hN hχ hε
  | exclusive =>
    have hn : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
    rw [diagonal_identity hN i,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (sub_pos.mpr hn))]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sub_nonneg.mpr hn.le))
    change ‖average .inclusive i F-F i‖ ≤ 2*H
    exact (norm_sub_le _ _).trans (by linarith [norm_average_le hN .inclusive i hF,hF i])

def cloudHistory {d N T} (X : Fin N → Path d T) (decay t : ℝ) (x : Space d) (r : ℝ) :=
  exp (-decay*(t-r)) • ∫ y, gradHeat d (t-r) (x-y) ∂cloudLaw (fun i => atTime (X i) r)

def densityHistory {d T χ R} (c : Continuum d T χ R) (t : ℝ) (x : Space d) (r : ℝ) :=
  exp (-c.decay*(t-r)) • ∫ y, c.density r y • gradHeat d (t-r) (x-y)

theorem cloudHistory_eq {d N T} (X : Fin N → Path d T) (decay t : ℝ) (x : Space d) (r : ℝ) :
    cloudHistory X decay t x r = (N:ℝ)⁻¹ • ∑ i, historyIntegrand decay t (X i) x r := by
  rw [cloudHistory,cloudLaw_integral _ (by unfold gradHeat heat; fun_prop)]
  simp only [historyIntegrand,← Finset.smul_sum,smul_smul,mul_comm (exp _)]

theorem historyIntegrand_cutoff_integrable {d T ε decay t} (hdecay : 0 ≤ decay) (hε : 0 < ε)
    (X : Path d T) (x : Space d) :
    IntervalIntegrable (historyIntegrand decay t X x) volume 0 (max (t-ε) 0) := by
  by_cases ht : ε ≤ t
  · rw [max_eq_left (sub_nonneg.mpr ht)]
    exact historyIntegrand_integrable hdecay hε ht X x
  · simp [max_eq_right (sub_nonpos.mpr (le_of_not_ge ht))]

theorem commonDrift_eq {d N T χ R ε} (hε : 0 < ε) (c : Continuum d T χ R)
    (X : Fin N → Path d T) (t : ℝ) (x : Space d) :
    commonDrift c ε X t x = initialDrift χ c.decay c.initialGradient t x +
      χ • ∫ r in (0:ℝ)..max (t-ε) 0, cloudHistory X c.decay t x r := by
  simp_rw [cloudHistory_eq,intervalIntegral.integral_smul,
    intervalIntegral.integral_finsetSum (fun i _ => historyIntegrand_cutoff_integrable c.decay_nonneg hε (X i) x)]
  simp [commonDrift,source,historyIntegrand,← Finset.smul_sum,smul_smul,mul_comm χ]

theorem cloudHistory_intervalIntegrable {d N T ε decay t} (hdecay : 0 ≤ decay) (hε : 0 < ε)
    (X : Fin N → Path d T) (x : Space d) :
    IntervalIntegrable (cloudHistory X decay t x) volume 0 (max (t-ε) 0) := by
  have h := (IntervalIntegrable.sum Finset.univ (fun i _ => historyIntegrand_cutoff_integrable (t := t) hdecay hε (X i) x)).smul (N:ℝ)⁻¹
  have he : (∑ i, historyIntegrand decay t (X i) x) =
      fun r => ∑ i, historyIntegrand decay t (X i) x r := funext (fun r => Finset.sum_apply r _ _)
  rw [he] at h
  rw [funext (cloudHistory_eq X decay t x)]
  exact h

theorem densityHistory_bound {d T χ R} (c : Continuum d T χ R) {s t : ℝ} (hs : s ∈ Icc 0 T)
    (hst : s < t) (x : Space d) : ‖densityHistory c t x s‖ ≤ gradientMassConstant d*R*halfKernel (t-s) := by
  have hlag := sub_pos.mpr hst
  have hw : exp (-c.decay*(t-s)) ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith [c.decay_nonneg]) hlag.le)
  rw [densityHistory,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  exact ((mul_le_of_le_one_left (norm_nonneg _) hw).trans (continuum_history_source_bound c hs hlag x)).trans_eq (by rw [halfKernel_inv_sqrt hlag.le]; ring)

theorem densityHistory_intervalIntegrable {d T χ R} (c : Continuum d T χ R) {a b t : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ t) (ht : t ≤ T) (x : Space d) :
    IntervalIntegrable (densityHistory c t x) volume a b := by
  have hρ : Measurable (fun q : ℝ × Space d => c.density q.1 q.2) := c.density_meas
  have hF : Measurable (fun q : ℝ × Space d => c.density q.1 q.2 • gradHeat d (t-q.1) (x-q.2)) := by
    unfold gradHeat heat; fun_prop
  have hm : Measurable (densityHistory c t x) := (by fun_prop : Measurable (fun r : ℝ => exp (-c.decay*(t-r)))).smul
    ((hF.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  apply (((halfKernel_intervalIntegrable t a b).const_mul (gradientMassConstant d*R)).1).mono' hm.aestronglyMeasurable
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)))]
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with r hr
  exact densityHistory_bound c ⟨ha.trans hr.1.le,hr.2.le.trans (hbt.trans ht)⟩ (hr.2.trans_le hbt) x

end ParabolicKS
