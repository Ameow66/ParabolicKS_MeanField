module

public import ParabolicKS.ContinuumFlux

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter

namespace ParabolicKS

theorem ae_open_time (t : ℝ) : ∀ᵐ r ∂(volume.restrict (Ioc 0 t)), r ∈ Ioo 0 t := by
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)))]
  exact ae_restrict_mem measurableSet_Ioo

theorem drift_integrable_densityLaw {d T χ R} (c : Continuum d T χ R) {s : ℝ} (hs : s ∈ Icc 0 T) :
    Integrable (c.drift s) (densityLaw (c.density s)) := by
  let := densityLaw_prob c hs
  exact (integrable_const R).mono'
    (c.drift_meas.comp ((measurable_const (a := s)).prodMk measurable_id)).aestronglyMeasurable
    (ae_of_all _ (densityLaw_bounds c hs).2.2.1)

/-- Smoothing the continuum flux at source time s shifts the heat lag by h. -/
theorem heat_continuumFluxDiv {d T χ R} (c : Continuum d T χ R) {s u h : ℝ}
    (hs : s ∈ Icc 0 T) (hu : 0 < u) (hh : 0 < h) (x : Space d) :
    (∫ z, heat d h (x-z)*continuumFluxDiv c u s z) = continuumFluxDiv c (u+h) s x := by
  let := densityLaw_prob c hs
  simp_rw [continuumFluxDiv_law c hs]
  exact heat_rawFlux _ hh hu (c.drift_meas.comp ((measurable_const (a := s)).prodMk measurable_id))
    (drift_integrable_densityLaw c hs) x

theorem heat_time_flux_product {d T χ R} (c : Continuum d T χ R) {h : ℝ} (hh : 0 < h) (t : Time T)
    (x : Space d) : Integrable (fun q : ℝ × Space d => heat d h (x-q.2)*continuumFluxDiv c (t.val-q.1) q.1 q.2)
      ((volume.restrict (Ioc 0 t.val)).prod volume) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 t.val)
  let g (r : ℝ) := R^2*gradientMassConstant d*halfKernel (t.val-r)
  let H (z : Space d) := heat d h (x-z)
  have hI : Integrable g μ := (((halfKernel_intervalIntegrable t.val 0 t.val).const_mul
    (R^2*gradientMassConstant d)).1)
  have hiH : Integrable H := (integrable_heat d hh).comp_sub_left x
  have hm : Measurable (fun q : ℝ × Space d => heat d h (x-q.2)*continuumFluxDiv c (t.val-q.1) q.1 q.2) :=
    (by unfold heat; fun_prop : Measurable (fun q : ℝ × Space d => heat d h (x-q.2))).mul
      (measurable_continuumFluxDiv c measurable_fst (measurable_const.sub measurable_fst) measurable_snd)
  apply (hI.mul_prod hiH).mono' hm.aestronglyMeasurable
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := (volume : Measure (Space d)))).tendsto_ae
    (ae_open_time t.val)] with q hq
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (heat_pos d hh _),mul_comm]
  exact mul_le_mul_of_nonneg_right (continuumFluxDiv_bound c ⟨hq.1.le,hq.2.le.trans t.prop.2⟩
    (sub_pos.mpr hq.2) q.2) (heat_pos d hh _).le

theorem continuum_mild_smoothed {d T χ R} (c : Continuum d T χ R) {h : ℝ} (hh : 0 < h)
    (t : Time T) (x : Space d) :
    evolve h (c.density t.val) x = evolve (h+t.val) (c.density 0) x -
      ∫ r in (0:ℝ)..t.val, continuumFluxDiv c (h+t.val-r) r x := by
  have hzero : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,t.prop.1.trans t.prop.2⟩
  let μ := densityLaw (c.density 0)
  let : IsProbabilityMeasure μ := densityLaw_prob c hzero
  obtain ht | ht := t.prop.1.eq_or_lt
  · simp [← ht]
  let H (z : Space d) := heat d h (x-z)
  let V (z : Space d) := evolve t.val (c.density 0) z
  let J (r : ℝ) (z : Space d) := continuumFluxDiv c (t.val-r) r z
  have hHV : Integrable (fun z => H z*V z) := by
    have hi := integrable_smoothMeasure_smul μ ht ((integrable_heat d hh).comp_sub_left x)
    apply hi.congr
    exact ae_of_all _ fun z => by
      change smoothMeasure t.val μ z*H z=H z*V z
      rw [mul_comm]; congr 1; exact smoothMeasure_density c hzero ht.ne' z
  have hinit : (∫ z, H z*V z) = evolve (h+t.val) (c.density 0) x := by
    have he := smoothMeasure_heat μ hh ht x
    simpa only [μ,smoothMeasure_density c hzero ht.ne',smoothMeasure_density c hzero (add_pos hh ht).ne',
      mul_comm (evolve t.val (c.density 0) _),H,V] using he
  have hp := heat_time_flux_product c hh t x
  have hJ : Integrable (fun z => ∫ r in (0:ℝ)..t.val, H z*J r z) := by
    simp_rw [intervalIntegral.integral_of_le ht.le]; exact hp.integral_prod_right
  have hsub : (∫ z, H z*c.density t.val z) = (∫ z, H z*V z) -
      ∫ z, ∫ r in (0:ℝ)..t.val, H z*J r z := by
    rw [← integral_sub hHV hJ]
    apply integral_congr_ae
    filter_upwards [c.mild t.val t.prop] with z hz
    change H z*c.density t.val z = H z*V z - ∫ r in (0:ℝ)..t.val, H z*J r z
    change c.density t.val z = V z - ∫ r in (0:ℝ)..t.val, J r z at hz
    rw [hz,mul_sub,intervalIntegral.integral_const_mul]
  have hflux : (∫ z, ∫ r in (0:ℝ)..t.val, H z*J r z) =
      ∫ r in (0:ℝ)..t.val, continuumFluxDiv c (h+t.val-r) r x := by
    simp_rw [intervalIntegral.integral_of_le ht.le]
    rw [← integral_integral_swap (f := fun r z => H z*J r z) hp]
    apply integral_congr_ae
    filter_upwards [ae_open_time t.val] with r hr
    have hs : r ∈ Icc 0 T := ⟨hr.1.le,hr.2.le.trans t.prop.2⟩
    simpa only [H,J,show t.val-r+h=h+t.val-r by ring] using heat_continuumFluxDiv c hs (sub_pos.mpr hr.2) hh x
  rw [evolve,ite_eq_right hh.ne']
  exact hsub.trans (congrArg₂ (·-·) hinit hflux)

end ParabolicKS
