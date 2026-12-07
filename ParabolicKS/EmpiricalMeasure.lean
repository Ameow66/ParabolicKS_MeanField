module

public import ParabolicKS.InitialField
public import ParabolicKS.MeasureSmoothing
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal

namespace ParabolicKS

def cloudLaw {d N} (X : Fin N → Space d) : Measure (Space d) :=
  (ENNReal.ofReal ((N:ℝ)⁻¹)) • Measure.map X Measure.count

instance {d N} (X : Fin N → Space d) : IsFiniteMeasure (cloudLaw X) := by
  constructor
  rw [cloudLaw,smul_apply]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem cloudLaw_integral {d N} (X : Fin N → Space d) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : Space d → E} (hf : StronglyMeasurable f) :
    (∫ y, f y ∂cloudLaw X) = (N:ℝ)⁻¹ • ∑ i, f (X i) := by
  have hX : Measurable X := measurable_of_finite _
  rw [cloudLaw,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),integral_map hX.aemeasurable
    hf.aestronglyMeasurable,integral_count]

theorem smoothMeasure_cloud {d N T} (h : ℝ) (X : Fin N → Path d T) (r : ℝ) (x : Space d) :
    smoothMeasure h (cloudLaw (fun i => atTime (X i) r)) x = smoothedCloud h X r x := by
  unfold smoothMeasure smoothedCloud
  rw [cloudLaw_integral _ (by unfold heat; fun_prop),smul_eq_mul]

theorem smoothMeasure_density {d T χ R} (c : Continuum d T χ R) {s h : ℝ} (hs : s ∈ Icc 0 T)
    (hh : h ≠ 0) (x : Space d) : smoothMeasure h (densityLaw (c.density s)) x = evolve h (c.density s) x := by
  rw [smoothMeasure,densityLaw_integral c hs,evolve,ite_eq_right hh]
  apply integral_congr_ae; exact ae_of_all _ (fun y => mul_comm _ _)

theorem densityLaw_bounds {d T χ R} (c : Continuum d T χ R) {s : ℝ} (hs : s ∈ Icc 0 T) :
    0 ≤ R ∧ (∀ᵐ y ∂volume, |c.density s y| ≤ R) ∧ (∀ y, ‖c.drift s y‖ ≤ R) ∧
      ∀ x y, ‖c.drift s x-c.drift s y‖ ≤ R*‖x-y‖ := by
  obtain ⟨a,b,L,ha,hb,hL,hR,hd,hsz,hl⟩ := c.regular s hs
  refine ⟨by linarith,hd.mono (fun y hy => hy.trans (by linarith)),fun y => (hsz y).trans (by linarith),?_⟩
  exact fun x y => (hl x y).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

theorem smoothed_density_bound {d T χ R} (c : Continuum d T χ R) {s h : ℝ} (hs : s ∈ Icc 0 T)
    (hh : 0 < h) (x : Space d) : 0 ≤ smoothMeasure h (densityLaw (c.density s)) x ∧
      smoothMeasure h (densityLaw (c.density s)) x ≤ R := by
  refine ⟨integral_nonneg (fun _ => (heat_pos d hh _).le),?_⟩
  have hR := densityLaw_bounds c hs
  have hI := ((integrable_heat d hh).comp_sub_left x).mul_const R
  have hpt : ∀ᵐ y ∂volume, ‖heat d h (x-y)*c.density s y‖ ≤ heat d h (x-y)*R := by
    filter_upwards [hR.2.1] with y hy
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (heat_pos d hh _)]
    exact mul_le_mul_of_nonneg_left hy (heat_pos d hh _).le
  rw [smoothMeasure_density c hs hh.ne',evolve,ite_eq_right hh.ne']
  have h := norm_integral_le_of_norm_le hI hpt
  rw [integral_mul_const,integral_sub_left_eq_self,integral_heat d hh,one_mul] at h
  exact (le_abs_self _).trans h

end ParabolicKS
