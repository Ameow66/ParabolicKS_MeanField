module

public import ParabolicKS.FluxProxy
public import ParabolicKS.Fluctuations

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal

namespace ParabolicKS

theorem empirical_flux_time_integrable {d N T χ R ε h} (hd : 2 ≤ d) (hN : 2 ≤ N)
    (hχ : 0 ≤ χ) (hε : 0 < ε) (hh : 0 < h) (c : Continuum d T χ R) (mode : Convention)
    (X : Fin N → Path d T) (t : Time T) (x : Space d) :
    IntervalIntegrable (fun r => smoothedEmpiricalFluxDiv c mode ε (h+t.val-r) X r x) volume 0 t.val := by
  have hT := t.prop.1.trans t.prop.2
  apply IntervalIntegrable.const_mul
  let F (i : Fin N) (r : ℝ) := inner ℝ (gradHeat d (h+t.val-r) (x-atTime (X i) r)) (driftAlong c mode ε X i r)
  suffices hi : ∀ i ∈ Finset.univ, IntervalIntegrable (F i) volume 0 t.val by
    rw [show (fun r => ∑ i, inner ℝ (gradHeat d (h+t.val-r) (x-atTime (X i) r)) (driftAlong c mode ε X i r)) =
        ∑ i,F i from funext (fun r => (Finset.sum_apply r Finset.univ F).symm)]
    exact IntervalIntegrable.sum Finset.univ hi
  intro i _
  let g (r : ℝ) := gradHeat d (h+t.val-r) (x-atTime (X i) r)
  let b := driftAlong c mode ε X i
  have hY := measurable_atTime (X i)
  have hg : Measurable g := by dsimp [g,gradHeat,heat]; fun_prop
  have hb : Measurable b := (measurable_particleDrift c hT mode ε X i).comp
    (measurable_id.prodMk (measurable_atTime (X i)))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t.prop.1]
  have hi := (integrableOn_driftAlong hd hN hT hχ hε c mode X i).mono_set
    (show Ioc 0 t.val ⊆ Icc 0 T from fun r hr => ⟨hr.1.le,hr.2.trans t.prop.2⟩)
  have hpair : Continuous (fun q : Space d × Space d => inner ℝ q.1 q.2) := by fun_prop
  apply (hi.norm.const_mul (heatSpatialSlope d h)).mono' (hpair.measurable.comp (hg.prodMk hb)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with r hr
  exact (norm_inner_le_norm (𝕜 := ℝ) (g r) (b r)).trans
    (mul_le_mul_of_nonneg_right (gradient_size_uniform hh (show h ≤ h+t.val-r by linarith [hr.2]) _) (norm_nonneg _))

theorem initial_noise_bound {d N T χ R ε h Ω} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : Continuum d T χ R} {mode} (sys : Coupling (N := N) P c mode ε)
    (hd : 2 ≤ d) (hN : 2 ≤ N) (hT : 0 ≤ T) (hχ : 0 ≤ χ) (hε : 0 < ε) (hh : 0 < h) :
    ∀ᵐ ω ∂P, ∀ (t : Time T) (x : Space d),
      let X := fun i => sys.particle i ω
      ENNReal.ofReal (|smoothedCloud (h+t.val) X 0 x-evolve (h+t.val) (c.density 0) x|+
        |spatialNoise c mode ε h X t x|) ≤ fluctuationSize c mode ε h X (fun i => sys.drivers.initial i ω) := by
  filter_upwards [physical_initial_field_le sys (by omega) hT hh] with ω hi t x
  dsimp only
  rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  apply (add_le_add (hi t x) (spatialNoise_le hd hN hχ hε c mode h _ t x)).trans_eq
  unfold fluctuationSize
  ring

theorem density_comparison {d N T χ R h A} (hd : 2 ≤ d) (hN : 2 ≤ N) (hχ : 0 ≤ χ) (hh : 0 < h)
    (c : Continuum d T χ R) (mode : Convention) (X : Fin N → Path d T)
    (hcut : sqrt (2*h)+diagonalBound d N χ (2*h) ≤ A)
    (hfree : ∀ (t : Time T) (x : Space d),
       |smoothedCloud (h+t.val) X 0 x-evolve (h+t.val) (c.density 0) x|+|spatialNoise c mode (2*h) h X t x| ≤ A)
    (t : Time T) :
    let D := densityError c h X
    D t.val ≤ A+gradientMassConstant d*fluxCoefficient d χ R*volterraHalf (fluxProxy A D) t.val := by
  let D := densityError c h X
  let B := fluxProxy A D
  let C := fluxCoefficient d χ R
  let G := gradientMassConstant d
  have hn : 0<N := by omega
  have hT := t.prop.1.trans t.prop.2
  have hε : 0 < 2*h := by positivity
  have hR := (densityLaw_bounds c t.prop).1
  have hC : 0 ≤ C := (fluxCoefficients_nonneg hχ hR).2
  have hG : 0 ≤ G := by dsimp [G,gradientMassConstant]; positivity
  have hA := (add_nonneg (sqrt_nonneg _) (diagonalBound_nonneg hd hN hχ hε)).trans hcut
  have hD := fun r (hr : r ∈ Icc 0 T) => (densityError_spec c hn hh X hr).2
  have hc : ContinuousOn D (Icc 0 T) := continuousOn_iff_continuous_domRestrict.mpr (continuous_densityError c hn hh X)
  have hB r (hr : r ∈ Icc 0 T) : 0 ≤ B r :=
    mul_nonneg (by linarith [(hD r hr).1] : 0 ≤ 1+D r)
      (add_nonneg (add_nonneg hA (hD r hr).1) (volterraHalf_bounds hT hc hD hr).1)
  have hI := fluxProxy_intervalIntegrable hT hA hc hD t.prop
  apply ciSup_le
  intro x
  let J (r : ℝ) := smoothedEmpiricalFluxDiv c mode (2*h) (h+t.val-r) X r x
  let V (r : ℝ) := continuumFluxDiv c (h+t.val-r) r x
  have hJ : IntervalIntegrable J volume 0 t.val := empirical_flux_time_integrable hd hN hχ hε hh c mode X t x
  have hV : IntervalIntegrable V volume 0 t.val := intervalIntegrable_smooth_flux c hh le_rfl t.prop.1 le_rfl t.prop.2 x
  have hpt : ∀ᵐ r ∂(volume : Measure ℝ), r ∈ Ioc 0 t.val →
      ‖J r-V r‖ ≤ G*C*(halfKernel (t.val-r)*B r) := by
    filter_upwards [(volume : Measure ℝ).ae_ne t.val] with r hne hr
    have hrT : r ∈ Icc 0 T := ⟨hr.1.le,hr.2.trans t.prop.2⟩
    have H := raw_divergence_difference c mode (2*h) hh (sub_pos.mpr (lt_of_le_of_ne hr.2 hne)) X hrT
      (mul_nonneg hC (hB r hrT)) (proxy_flux_bound hd hN hχ hh c mode X hcut ⟨r,hrT⟩) x
    rw [show t.val-r+h=h+t.val-r by ring] at H
    exact H.trans_eq (by ring)
  have H := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) t.prop.1 (f := fun r => J r-V r) hpt
    (hI.const_mul (G*C))
  rw [intervalIntegral.integral_sub hJ hV,intervalIntegral.integral_const_mul,Real.norm_eq_abs] at H
  change |smoothedCloud h X t.val x-evolve h (c.density t.val) x| ≤ _
  rw [empirical_mild_identity hd hN hχ hε hh c mode X t x,continuum_mild_smoothed c hh t x]
  let U := smoothedCloud (h+t.val) X 0 x-evolve (h+t.val) (c.density 0) x
  let M := spatialNoise c mode (2*h) h X t x
  rw [show smoothedCloud (h+t.val) X 0 x-(∫ r in (0:ℝ)..t.val,J r)+M-
      (evolve (h+t.val) (c.density 0) x-(∫ r in (0:ℝ)..t.val,V r)) =
      (U+M)-((∫ r in (0:ℝ)..t.val,J r)-(∫ r in (0:ℝ)..t.val,V r)) by dsimp only [U]; ring]
  exact (abs_sub _ _).trans (add_le_add ((abs_add_le ..).trans (hfree t x)) H)

end ParabolicKS
