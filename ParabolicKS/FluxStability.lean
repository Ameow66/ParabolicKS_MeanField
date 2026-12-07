module

public import ParabolicKS.FieldStability
public import ParabolicKS.SpatialFlux

@[expose] public section
noncomputable section
open MeasureTheory Set Real

namespace ParabolicKS

theorem smoothMeasure_double_bound {d} (μ : Measure (Space d)) [IsFiniteMeasure μ] {h Q : ℝ} (hh : 0 < h)
    (hQ : ∀ y, smoothMeasure h μ y ≤ Q) (x : Space d) : smoothMeasure (2*h) μ x ≤ Q := by
  have hg (z : Space d) : 0 ≤ heat d h (x-z) := (heat_pos d hh _).le
  have hi := integrable_smoothMeasure_smul μ hh ((integrable_heat d hh).comp_sub_left x)
  have hj := ((integrable_heat d hh).comp_sub_left x).const_mul Q
  rw [two_mul, ← smoothMeasure_heat μ hh hh x]
  have hl := integral_mono (f := fun z => smoothMeasure h μ z*heat d h (x-z)) hi hj
    (fun z => mul_le_mul_of_nonneg_right (hQ z) (hg z))
  simpa only [integral_const_mul,integral_sub_left_eq_self,integral_heat d hh,mul_one] using hl

theorem cloudFlux_force_error {d N T χ R} (c : Continuum d T χ R) (mode : Convention) (ε : ℝ) {h : ℝ}
    (hh : 0 < h) (X : Fin N → Path d T) (s : ℝ) {V : ℝ}
    (hV : ∀ i, ‖driftAlong c mode ε X i s-c.drift s (atTime (X i) s)‖ ≤ V) (x : Space d) :
    ‖cloudFlux c mode ε h X s x - smoothFlux h (cloudLaw (fun i => atTime (X i) s)) (c.drift s) x‖ ≤
      smoothedCloud h X s x*V := by
  let g (i : Fin N) := heat d h (x-atTime (X i) s)
  let b i := driftAlong c mode ε X i s - c.drift s (atTime (X i) s)
  have hb : Measurable (c.drift s) := c.drift_meas.comp ((measurable_const (a := s)).prodMk measurable_id)
  have hm : StronglyMeasurable (fun z => heat d h (x-z) • c.drift s z) := by unfold heat; fun_prop
  unfold cloudFlux smoothFlux
  rw [cloudLaw_integral _ hm, ← smul_sub,← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  change ‖(N:ℝ)⁻¹ • ∑ i, g i • b i‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  calc
    _ ≤ (N:ℝ)⁻¹*∑ i, g i*V := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (heat_pos d hh _)]
      exact mul_le_mul_of_nonneg_left (hV i) (heat_pos d hh _).le
    _ = _ := by rw [← Finset.sum_mul]; unfold smoothedCloud; dsimp [g]; ring

theorem flux_commutator_difference {d} (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {h R D Q : ℝ} (hh : 0 < h) (hR : 0 ≤ R) {b : Space d → Space d} (hbm : Measurable b)
    (hsize : ∀ x, ‖b x‖ ≤ R) (hLip : ∀ x y, ‖b x-b y‖ ≤ R*‖x-y‖)
    (hD : ∀ z, |smoothMeasure h μ z-smoothMeasure h ν z| ≤ D)
    (hQ : ∀ z, smoothMeasure h μ z ≤ Q) (hν : ∀ z, smoothMeasure h ν z ≤ R) (x : Space d) :
    ‖smoothFlux h μ b x-smoothFlux h ν b x‖ ≤
      R*D+(R*commutatorConstant d*sqrt h)*(Q+R) := by
  let k := R*commutatorConstant d*sqrt h
  have hk : 0 ≤ k := by dsimp [k,commutatorConstant]; positivity
  have hI (ρ : Measure (Space d)) [IsFiniteMeasure ρ] : Integrable b ρ :=
    (integrable_const R).mono' hbm.aestronglyMeasurable (ae_of_all _ hsize)
  have h₁ := (heat_flux_commutator μ hh hR hbm (hI μ) hLip x).trans
    (mul_le_mul_of_nonneg_left (smoothMeasure_double_bound μ hh hQ x) hk)
  have h₂ := (heat_flux_commutator ν hh hR hbm (hI ν) hLip x).trans
    (mul_le_mul_of_nonneg_left (smoothMeasure_double_bound ν hh hν x) hk)
  have hmid : ‖smoothMeasure h μ x • b x-smoothMeasure h ν x • b x‖ ≤ R*D := by
    rw [← sub_smul,norm_smul,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul (hsize _) (hD _) (abs_nonneg _) hR
  have he : smoothFlux h μ b x-smoothFlux h ν b x =
      ((smoothFlux h μ b x-smoothMeasure h μ x • b x) +
       (smoothMeasure h μ x • b x-smoothMeasure h ν x • b x)) -
      (smoothFlux h ν b x-smoothMeasure h ν x • b x) := by abel
  rw [he]
  apply (norm_sub_le _ _).trans
  exact (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ hmid)) h₂).trans_eq (by ring)

theorem field_flux_bound {d N T χ R h} (hd : 2 ≤ d) (hN : 2 ≤ N) (hχ : 0 ≤ χ) (hh : 0 < h)
    (c : Continuum d T χ R) (mode : Convention) (X : Fin N → Path d T) (s : Time T) (x : Space d) :
    let D := densityError c h X
    let V := diagonalBound d N χ (2*h) + 2*χ*gradientMassConstant d*(R*sqrt (2*h)+volterraHalf D s.val)
    ‖cloudFlux c mode (2*h) h X s.val x-smoothFlux h (densityLaw (c.density s.val)) (c.drift s.val) x‖ ≤
      (R+D s.val)*V + (R*D s.val+R*commutatorConstant d*sqrt h*((R+D s.val)+R)) := by
  let D := densityError c h X
  let Y i := atTime (X i) s.val
  let μ := cloudLaw Y
  let ν := densityLaw (c.density s.val)
  let : IsProbabilityMeasure ν := densityLaw_prob c s.prop
  let V := diagonalBound d N χ (2*h) + 2*χ*gradientMassConstant d*(R*sqrt (2*h)+volterraHalf D s.val)
  have hN₀ : 0<N := by omega
  have hV (i : Fin N) : ‖driftAlong c mode (2*h) X i s.val-c.drift s.val (Y i)‖ ≤ V := by
    exact (norm_sub_le_norm_sub_add_norm_sub _ (commonDrift c (2*h) X s.val (Y i)) _).trans
      (add_le_add (individual_commonDrift hd hN hχ (by positivity) c mode X i s.val (Y i))
        (commonDrift_stability c hN₀ hχ hh X s (Y i)))
  have hV₀ := (norm_nonneg _).trans (hV ⟨0,hN₀⟩)
  have hR := densityLaw_bounds c s.prop
  have hν (z : Space d) : smoothMeasure h ν z ≤ R := (smoothed_density_bound c s.prop hh z).2
  have hdiff (z : Space d) : |smoothMeasure h μ z-smoothMeasure h ν z| ≤ D s.val := by
    rw [show smoothMeasure h μ z=_ from smoothMeasure_cloud h X s.val z,
      show smoothMeasure h ν z=_ from smoothMeasure_density c s.prop hh.ne' z]
    exact (densityError_spec c hN₀ hh X s.prop).1 z
  have hμ (z : Space d) : smoothMeasure h μ z ≤ R+D s.val := by linarith [(abs_le.mp (hdiff z)).2,hν z]
  have hforce := cloudFlux_force_error c mode (2*h) hh X s.val hV x
  have hqat : smoothedCloud h X s.val x ≤ R+D s.val := (smoothMeasure_cloud h X s.val x) ▸ hμ x
  have hcomm := flux_commutator_difference μ ν hh hR.1
    (c.drift_meas.comp ((measurable_const (a := s.val)).prodMk measurable_id)) hR.2.2.1 hR.2.2.2 hdiff hμ hν x
  exact (norm_sub_le_norm_sub_add_norm_sub _ (smoothFlux h μ (c.drift s.val) x) _).trans
    (add_le_add (hforce.trans (mul_le_mul_of_nonneg_right hqat hV₀)) hcomm)

end ParabolicKS
