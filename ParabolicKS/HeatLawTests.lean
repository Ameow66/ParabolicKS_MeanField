module

public import ParabolicKS.DensityError
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology NNReal

namespace ParabolicKS

theorem heat_test_error {d} (μ : Measure (Space d)) [IsProbabilityMeasure μ] {h : ℝ} (hh : 0 < h)
    {f : Space d → ℝ} {L : ℝ≥0} (hL : LipschitzWith L f) {B : ℝ} (hb : ∀ z, |f z| ≤ B) :
    |(∫ z,smoothMeasure h μ z*f z)-(∫ z,f z ∂μ)| ≤ L*commutatorConstant d*sqrt h := by
  let g (q : Space d × Space d) := heat d h (q.2-q.1)
  have hg : Measurable g := by dsimp [g,heat]; fun_prop
  have hmass (y : Space d) : (∫ z, ‖g (y,z)‖) = 1 := by
    change (∫ z, |heat d h (z-y)|)=1
    simp only [abs_of_pos (heat_pos d hh _),integral_sub_right_eq_self,integral_heat d hh]
  have gi : Integrable g (μ.prod volume) := (integrable_prod_iff hg.aestronglyMeasurable).2
    ⟨ae_of_all _ (fun y => (integrable_heat d hh).comp_sub_right y),by simp only [hmass]; exact integrable_const _⟩
  let F (q : Space d × Space d) := g q*f q.2
  have hm : Measurable F := hg.mul (hL.continuous.measurable.comp measurable_snd)
  have hprod : Integrable F (μ.prod volume) := (gi.mul_const B).mono' hm.aestronglyMeasurable <| ae_of_all _ (fun q => by
    change |g q*f q.2| ≤ g q*B
    rw [abs_mul,abs_of_pos (heat_pos d hh _)]
    exact mul_le_mul_of_nonneg_left (hb _) (heat_pos d hh _).le)
  let J (y : Space d) := ∫ z, F (y,z)
  have hJ : Integrable J μ := hprod.integral_prod_left
  have hf : Integrable f μ := (integrable_const B).mono' hL.continuous.aestronglyMeasurable (ae_of_all _ hb)
  have he (y : Space d) : J y = ∫ z, heat d h z*f (y-z) := by
    have H := integral_sub_left_eq_self (fun z => heat d h z*f (y-z)) volume y
    change (∫ z,heat d h (z-y)*f z) = _
    have hsym (z : Space d) : heat d h (y-z) = heat d h (z-y) := by simp only [heat,norm_sub_rev y z]
    simpa only [sub_sub_cancel,hsym] using H
  have hpt (y : Space d) : ‖J y-f y‖ ≤ L*commutatorConstant d*sqrt h := by
    rw [he]
    exact heat_shift_lipschitz hh L.coe_nonneg hL.continuous.measurable (fun z w => hL.dist_le_mul z w) y
  have hid : (∫ z,smoothMeasure h μ z*f z) = ∫ y,J y ∂μ := by
    change _ = ∫ y, ∫ z, F (y,z) ∂volume ∂μ
    rw [integral_integral_swap hprod]
    simp only [F,g,smoothMeasure,integral_mul_const]
  rw [hid,← integral_sub hJ hf]
  exact (norm_integral_le_of_norm_le_const (ae_of_all _ hpt)).trans_eq (by simp)

theorem smoothMeasure_determines_law {d} (μ ν : Measure (Space d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (he : ∀ h : ℝ, 0<h → ∀ x, smoothMeasure h μ x=smoothMeasure h ν x) : μ=ν := by
  let U : ProbabilityMeasure (Space d) := ⟨μ,inferInstance⟩
  let V : ProbabilityMeasure (Space d) := ⟨ν,inferInstance⟩
  have hlim : Tendsto (fun _ : ℕ => U) atTop (𝓝 V) := by
    apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
    rintro f ⟨B,hB⟩ ⟨L,hL⟩
    have hb (z : Space d) : |f z| ≤ B+|f 0| := by
      have H := abs_add_le (f z-f 0) (f 0); rw [sub_add_cancel] at H
      exact H.trans (add_le_add (hB z 0) le_rfl)
    have H (s : ℝ) (hs : 0<s) : |(∫ z,f z ∂μ)-(∫ z,f z ∂ν)| ≤ 2*(L*commutatorConstant d)*s := by
      have hh := sq_pos_of_pos hs
      have h₁ := heat_test_error μ hh hL hb
      have h₂ := heat_test_error ν hh hL hb
      simp_rw [he _ hh] at h₁
      rw [abs_sub_comm,sqrt_sq hs.le] at h₁
      rw [sqrt_sq hs.le] at h₂
      exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
    have hpos : (0:ℝ) < 1+2*(L*commutatorConstant d) := by dsimp [commutatorConstant]; positivity
    have hzero : (∫ z,f z ∂μ)=(∫ z,f z ∂ν) := by
      by_contra hne
      let a := |(∫ z,f z ∂μ)-(∫ z,f z ∂ν)|
      have ha : 0 < a := abs_pos.mpr (sub_ne_zero.mpr hne)
      let s := a/(1+2*(L*commutatorConstant d))
      have hs : 0<s := div_pos ha hpos
      have heq : s*(1+2*(L*commutatorConstant d))=a := div_mul_cancel₀ _ hpos.ne'
      have := H s hs; change a ≤ _ at this
      nlinarith
    change Tendsto (fun _ : ℕ => ∫ z,f z ∂μ) atTop (𝓝 (∫ z,f z ∂ν))
    rw [hzero]; exact tendsto_const_nhds
  exact congrArg (fun Q : ProbabilityMeasure (Space d) => Q.val) (tendsto_nhds_unique tendsto_const_nhds hlim)

theorem smoothMeasure_lag {d} (μ : Measure (Space d)) [IsProbabilityMeasure μ] {u h : ℝ}
    (hu : 0<u) (hh : 0<h) (x : Space d) :
    |smoothMeasure (u+h) μ x-smoothMeasure u μ x| ≤ heatSpatialSlope d u*commutatorConstant d*sqrt h := by
  unfold smoothMeasure
  rw [← integral_sub (integrable_heat_translate_measure μ (add_pos hu hh) x) (integrable_heat_translate_measure μ hu x)]
  exact (norm_integral_le_of_norm_le_const (μ := μ) (f := fun y => heat d (u+h) (x-y)-heat d u (x-y))
    (ae_of_all _ (fun y => heat_lag_increment hu le_rfl hh (x-y)))).trans_eq (by simp)

theorem coarse_density_comparison {d N T χ R h u} (c : Continuum d T χ R) (hN : 0<N) (hu : 0<u) (hh : 0<h)
    (X : Fin N → Path d T) (t : Time T) (x : Space d) :
    |smoothedCloud (u+h) X t.val x-smoothMeasure (u+h) (densityLaw (c.density t.val)) x| ≤ densityError c h X t.val := by
  let μ := cloudLaw (fun i => atTime (X i) t.val)
  let ν := densityLaw (c.density t.val)
  let D := densityError c h X t.val
  let : IsProbabilityMeasure ν := densityLaw_prob c t.prop
  have ht (z : Space d) : |smoothMeasure h μ z-smoothMeasure h ν z| ≤ D := by
    rw [show smoothMeasure h μ z=_ from smoothMeasure_cloud h X t.val z,
      show smoothMeasure h ν z=_ from smoothMeasure_density c t.prop hh.ne' z]
    exact (densityError_spec c hN hh X t.prop).1 z
  change |smoothedCloud (u+h) X t.val x-smoothMeasure (u+h) ν x| ≤ D
  rw [← smoothMeasure_cloud,← smoothMeasure_heat _ hu hh,← smoothMeasure_heat ν hu hh]
  have hg := (integrable_heat d hu).comp_sub_left x
  have hI (ρ : Measure (Space d)) [IsFiniteMeasure ρ] : Integrable (fun z => smoothMeasure h ρ z*heat d u (x-z)) :=
    integrable_smoothMeasure_smul ρ hh hg
  change |(∫ z,smoothMeasure h μ z*heat d u (x-z))-(∫ z,smoothMeasure h ν z*heat d u (x-z))| ≤ D
  rw [← integral_sub (hI μ) (hI ν)]
  have hpt (z : Space d) : ‖smoothMeasure h μ z*heat d u (x-z)-smoothMeasure h ν z*heat d u (x-z)‖ ≤ D*heat d u (x-z) := by
    rw [← sub_mul,Real.norm_eq_abs,abs_mul,abs_of_pos (heat_pos d hu _)]
    exact mul_le_mul_of_nonneg_right (ht z) (heat_pos d hu _).le
  have H := norm_integral_le_of_norm_le (hg.const_mul D) (ae_of_all _ hpt)
  rw [integral_const_mul,integral_sub_left_eq_self,integral_heat d hu,mul_one] at H
  exact H

end ParabolicKS
