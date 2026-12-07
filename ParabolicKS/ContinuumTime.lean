module

public import ParabolicKS.ContinuumMild
public import ParabolicKS.HeatTimeRegularity

@[expose] public section
noncomputable section
open MeasureTheory Set Real

namespace ParabolicKS

theorem integrable_flux_observable {d T χ R} (c : Continuum d T χ R) {s u h : ℝ} (hs : s ∈ Icc 0 T)
    (hh : 0 < h) (hu : h ≤ u) (x : Space d) :
    Integrable (fun y => inner ℝ (gradHeat d u (x-y)) (c.drift s y)) (densityLaw (c.density s)) := by
  have hg : Measurable (fun y => gradHeat d u (x-y)) := by unfold gradHeat heat; fun_prop
  have hb : Measurable (c.drift s) := c.drift_meas.comp ((measurable_const (a := s)).prodMk measurable_id)
  have hi : Continuous (fun q : Space d × Space d => inner ℝ q.1 q.2) := by fun_prop
  apply ((drift_integrable_densityLaw c hs).norm.const_mul (heatSpatialSlope d h)).mono'
    (hi.measurable.comp (hg.prodMk hb)).aestronglyMeasurable
  exact ae_of_all _ fun y => (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (gradient_size_uniform hh hu _) (norm_nonneg _))

theorem continuumFlux_uniform {d T χ R} (c : Continuum d T χ R) {s u h : ℝ} (hs : s ∈ Icc 0 T)
    (hh : 0 < h) (hu : h ≤ u) (x : Space d) :
    |continuumFluxDiv c u s x| ≤ heatSpatialSlope d h*R := by
  let μ := densityLaw (c.density s)
  let : IsProbabilityMeasure μ := densityLaw_prob c hs
  have hb := (densityLaw_bounds c hs).2.2.1
  have hpt (y : Space d) : |inner ℝ (gradHeat d u (x-y)) (c.drift s y)| ≤ heatSpatialSlope d h*R :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (gradient_size_uniform hh hu _) (hb y)
      (norm_nonneg _) (heatSpatialSlope_nonneg d hh))
  rw [continuumFluxDiv_law c hs]
  simpa only [integral_const,probReal_univ,one_smul,Real.norm_eq_abs,μ] using
    norm_integral_le_of_norm_le (μ := μ) (f := fun y => inner ℝ (gradHeat d u (x-y)) (c.drift s y))
      (integrable_const _) (ae_of_all _ hpt)

theorem continuumFlux_lag_increment {d T χ R} (c : Continuum d T χ R) {s u v h : ℝ} (hs : s ∈ Icc 0 T)
    (hh : 0 < h) (hu : h ≤ u) (hv : 0 < v) (x : Space d) :
    |continuumFluxDiv c (u+v) s x-continuumFluxDiv c u s x| ≤
      gradHeatSpatialSlope d h*commutatorConstant d*sqrt v*R := by
  let μ := densityLaw (c.density s)
  let : IsProbabilityMeasure μ := densityLaw_prob c hs
  rw [continuumFluxDiv_law c hs,continuumFluxDiv_law c hs,
    ← integral_sub (integrable_flux_observable c hs hh (u := u+v) (by linarith) x) (integrable_flux_observable c hs hh hu x)]
  have hpt (y : Space d) : |inner ℝ (gradHeat d (u+v) (x-y)) (c.drift s y)-
      inner ℝ (gradHeat d u (x-y)) (c.drift s y)| ≤
      gradHeatSpatialSlope d h*commutatorConstant d*sqrt v*R := by
    rw [← inner_sub_left]
    have h := gradHeat_lag_increment hh hu hv (x-y)
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul h ((densityLaw_bounds c hs).2.2.1 y)
      (norm_nonneg _) ((norm_nonneg _).trans h))
  simpa only [integral_const,probReal_univ,one_smul,Real.norm_eq_abs,μ] using
    norm_integral_le_of_norm_le (μ := μ) (f := fun y => inner ℝ (gradHeat d (u+v) (x-y)) (c.drift s y)-
      inner ℝ (gradHeat d u (x-y)) (c.drift s y)) (integrable_const _) (ae_of_all _ hpt)

theorem intervalIntegrable_smooth_flux {d T χ R} (c : Continuum d T χ R) {h a b t : ℝ}
    (hh : 0 < h) (ha : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ t) (ht : t ≤ T) (x : Space d) :
    IntervalIntegrable (fun r => continuumFluxDiv c (h+t-r) r x) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  apply (integrableOn_const measure_Ioc_lt_top.ne (C := heatSpatialSlope d h*R)).mono'
    (measurable_continuumFluxDiv c measurable_id (measurable_const.sub measurable_id) measurable_const).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with r hr
  exact continuumFlux_uniform c ⟨ha.trans hr.1.le,hr.2.trans (hbt.trans ht)⟩ hh (show h ≤ h+t-r by linarith [hr.2]) x

theorem smooth_density_time_increment {d T χ R} (c : Continuum d T χ R) {h : ℝ} (hh : 0 < h)
    (s t : Time T) (hst : s.val ≤ t.val) (x : Space d) :
    |evolve h (c.density t.val) x-evolve h (c.density s.val) x| ≤
      (heatSpatialSlope d h+T*gradHeatSpatialSlope d h*R)*commutatorConstant d*sqrt (t.val-s.val) +
      (t.val-s.val)*(heatSpatialSlope d h*R) := by
  rcases hst.eq_or_lt with he | hst
  · simp [he]
  let v := t.val-s.val
  have hv : 0 < v := sub_pos.mpr hst
  have hzero : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,t.prop.1.trans t.prop.2⟩
  let μ := densityLaw (c.density 0)
  let : IsProbabilityMeasure μ := densityLaw_prob c hzero
  let J (u r : ℝ) := continuumFluxDiv c (h+u-r) r x
  let C := gradHeatSpatialSlope d h*commutatorConstant d*sqrt v*R
  have hC : 0 ≤ C := by dsimp [C,commutatorConstant]; positivity [gradHeatSpatialSlope_nonneg d hh,(densityLaw_bounds c hzero).1]
  have hds := (add_pos_of_pos_of_nonneg hh s.prop.1)
  have hdt := (add_pos_of_pos_of_nonneg hh t.prop.1)
  have hi : |evolve (h+t.val) (c.density 0) x-evolve (h+s.val) (c.density 0) x| ≤
      heatSpatialSlope d h*commutatorConstant d*sqrt v := by
    rw [← smoothMeasure_density c hzero hdt.ne',← smoothMeasure_density c hzero hds.ne',
      smoothMeasure,smoothMeasure, ← integral_sub (integrable_heat_translate_measure μ hdt x) (integrable_heat_translate_measure μ hds x)]
    have hpt (y : Space d) : |heat d (h+t.val) (x-y)-heat d (h+s.val) (x-y)| ≤
        heatSpatialSlope d h*commutatorConstant d*sqrt v := by
      rw [show h+t.val=h+s.val+v by dsimp [v]; ring]
      exact heat_lag_increment hh (by linarith [s.prop.1] : h ≤ h+s.val) hv (x-y)
    simpa only [integral_const,probReal_univ,one_smul,Real.norm_eq_abs,μ] using
      norm_integral_le_of_norm_le (μ := μ) (f := fun y => heat d (h+t.val) (x-y)-heat d (h+s.val) (x-y))
        (integrable_const _) (ae_of_all _ hpt)
  have htI := intervalIntegrable_smooth_flux c hh le_rfl s.prop.1 hst.le t.prop.2 x
  have hsI := intervalIntegrable_smooth_flux c hh le_rfl s.prop.1 le_rfl s.prop.2 x
  have hrI := intervalIntegrable_smooth_flux c hh s.prop.1 hst.le le_rfl t.prop.2 x
  have hold : |∫ r in (0:ℝ)..s.val, J t.val r-J s.val r| ≤ T*C := by
    have hpt : ∀ r ∈ Ioc 0 s.val, ‖J t.val r-J s.val r‖ ≤ C := by
      intro r hr
      have he : h+t.val-r=(h+s.val-r)+v := by dsimp [v]; ring
      dsimp only [J]; rw [he]
      exact continuumFlux_lag_increment c ⟨hr.1.le,hr.2.trans s.prop.2⟩ hh (by linarith [hr.2]) hv x
    have H := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) s.prop.1
      (f := fun r => J t.val r-J s.val r) (ae_of_all _ hpt) (intervalIntegrable_const (c := C))
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at H
    exact H.trans (mul_le_mul_of_nonneg_right s.prop.2 hC)
  have hnew : |∫ r in s.val..t.val, J t.val r| ≤ v*(heatSpatialSlope d h*R) := by
    have H := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hst.le (f := J t.val)
      (g := fun _ => heatSpatialSlope d h*R) (ae_of_all _ (fun r hr =>
        continuumFlux_uniform c ⟨s.prop.1.trans hr.1.le,hr.2.trans t.prop.2⟩ hh
          (show h ≤ h+t.val-r by linarith [hr.2]) x)) intervalIntegrable_const
    simpa only [intervalIntegral.integral_const,smul_eq_mul,Real.norm_eq_abs,v] using H
  rw [intervalIntegral.integral_sub htI hsI] at hold
  rw [continuum_mild_smoothed c hh t x,continuum_mild_smoothed c hh s x,
    ← intervalIntegral.integral_add_adjacent_intervals htI hrI]
  change |(_-((∫ r in (0:ℝ)..s.val,J t.val r)+(∫ r in s.val..t.val,J t.val r)))-(_-(∫ r in (0:ℝ)..s.val,J s.val r))| ≤ _
  change |(∫ r in (0:ℝ)..s.val,J t.val r)-(∫ r in (0:ℝ)..s.val,J s.val r)| ≤ T*C at hold
  dsimp only [C] at hold
  change _ ≤ _*_*sqrt v+v*_
  rw [abs_le] at hi hold hnew ⊢
  constructor <;> linarith

end ParabolicKS
