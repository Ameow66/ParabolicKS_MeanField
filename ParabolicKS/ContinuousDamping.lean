module

public import ParabolicKS.Damping
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
noncomputable section
open MeasureTheory Real Set

namespace ParabolicKS

def dampingWeight (b t s : ℝ) := exp ((s-t)*b)

private theorem weight_deriv (b t s : ℝ) :
    HasDerivAt (dampingWeight b t) (b*dampingWeight b t s) s := by
  have h := ((((hasDerivAt_id s).sub_const t).mul_const b).exp)
  unfold dampingWeight
  simpa [mul_comm] using h

theorem dampingWeight_mass (b t : ℝ) :
    (∫ s in (0:ℝ)..t, b*dampingWeight b t s) = 1-dampingWeight b t 0 := by
  have hI : Continuous (fun s => b*dampingWeight b t s) := by unfold dampingWeight; fun_prop
  simpa [dampingWeight] using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => weight_deriv b t s) (hI.intervalIntegrable 0 t)

/-- Variation of constants for a time primitive with merely integrable density. -/
theorem dampingWeight_primitive (b t : ℝ) {G : ℝ → ℝ} (hG : IntervalIntegrable G volume 0 t) :
    (∫ s in (0:ℝ)..t, dampingWeight b t s * G s) =
    (∫ s in (0:ℝ)..t, G s) -
      ∫ s in (0:ℝ)..t, b*dampingWeight b t s * ∫ r in (0:ℝ)..s, G r := by
  let w := dampingWeight b t
  let A (s : ℝ) := ∫ r in (0:ℝ)..s, G r
  have hw : ContDiff ℝ 1 w := by change ContDiff ℝ 1 (fun s : ℝ => exp ((s-t)*b)); fun_prop
  have hA := hG.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have hid := hw.contDiffOn.absolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul hA
  have heq : (∫ s in (0:ℝ)..t, w s * deriv A s) = ∫ s in (0:ℝ)..t, w s * G s := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hG.ae_hasDerivAt_integral] with s hs hst
    rw [show deriv A s = G s from (hs (uIoc_subset_uIcc hst) 0 (by simp)).deriv]
  change (∫ s in (0:ℝ)..t, w s * deriv A s) =
    w t * A t - w 0 * A 0 - ∫ s in (0:ℝ)..t, deriv w s * A s at hid
  rw [heq] at hid
  simp only [show w t = 1 by simp [w,dampingWeight], show A 0 = 0 by simp [A],
    mul_zero, sub_zero, one_mul] at hid
  simpa only [w,A,(weight_deriv b t _).deriv] using hid

/-- The left side is computed entirely from a continuous trajectory observable F and its
drift B. The right side needs only the continuous undamped residual M. -/
theorem damped_residual_identity (b t : ℝ) {F B : ℝ → ℝ}
    (hF : ContinuousOn F (uIcc 0 t)) (hB : IntervalIntegrable B volume 0 t) :
    let M s := F s - F 0 + ∫ r in (0:ℝ)..s, B r + b*F r
    F t - dampingWeight b t 0 * F 0 + (∫ s in (0:ℝ)..t, dampingWeight b t s*B s) =
      M t - ∫ s in (0:ℝ)..t, b*dampingWeight b t s*M s := by
  let w := dampingWeight b t
  let G s := B s + b*F s
  let A s := ∫ r in (0:ℝ)..s, G r
  have hw : Continuous w := by change Continuous (fun s : ℝ => exp ((s-t)*b)); fun_prop
  have hG : IntervalIntegrable G volume 0 t := hB.add (hF.intervalIntegrable.const_mul b)
  have hA : ContinuousOn A (uIcc 0 t) :=
    (hG.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)).continuousOn
  have hc : ContinuousOn (fun s => b*w s) (uIcc 0 t) := (continuous_const.mul hw).continuousOn
  have hwb := hB.continuousOn_mul hw.continuousOn
  have hwf := (hc.mul hF).intervalIntegrable (μ := volume)
  have hwc := (hc.mul (continuousOn_const (c := F 0))).intervalIntegrable (μ := volume)
  have hwa := (hc.mul hA).intervalIntegrable (μ := volume)
  change IntervalIntegrable (fun s => b*w s*F s) volume 0 t at hwf
  change IntervalIntegrable (fun s => b*w s*F 0) volume 0 t at hwc
  change IntervalIntegrable (fun s => b*w s*A s) volume 0 t at hwa
  have hid := dampingWeight_primitive b t hG
  have hg : (∫ s in (0:ℝ)..t, w s*G s) =
      (∫ s in (0:ℝ)..t, w s*B s) + ∫ s in (0:ℝ)..t, b*w s*F s := by
    rw [← intervalIntegral.integral_add hwb hwf]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp [G]; ring
  change (∫ s in (0:ℝ)..t, w s * G s) = A t - ∫ s in (0:ℝ)..t, b*w s*A s at hid
  rw [hg] at hid
  have hsplit : (∫ s in (0:ℝ)..t, b*w s*(F s-F 0+A s)) =
      (∫ s in (0:ℝ)..t, b*w s*F s) - (1-w 0)*F 0 + ∫ s in (0:ℝ)..t, b*w s*A s := by
    rw [← dampingWeight_mass b t, ← intervalIntegral.integral_mul_const]
    change _ = ((∫ s in (0:ℝ)..t, b*w s*F s)-(∫ s in (0:ℝ)..t, b*w s*F 0)) +
      ∫ s in (0:ℝ)..t, b*w s*A s
    rw [← intervalIntegral.integral_sub hwf hwc]
    have hsub : IntervalIntegrable (fun s => b*w s*F s-b*w s*F 0) volume 0 t := hwf.sub hwc
    rw [← intervalIntegral.integral_add hsub hwa]
    apply intervalIntegral.integral_congr
    intro s _
    ring
  change F t-w 0*F 0+(∫ s in (0:ℝ)..t, w s*B s) =
    F t-F 0+A t-∫ s in (0:ℝ)..t, b*w s*(F s-F 0+A s)
  rw [hsplit]; linarith

theorem damped_residual_le {b t K : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) {M : ℝ → ℝ}
    (hM : ContinuousOn M (Icc 0 t)) (hK : ∀ s ∈ Icc 0 t, |M s| ≤ K) :
    |M t - ∫ s in (0:ℝ)..t, b*dampingWeight b t s*M s| ≤ 2*K := by
  have hw : Continuous (fun s => b*dampingWeight b t s) := by unfold dampingWeight; fun_prop
  have hw₀ (s : ℝ) : 0 ≤ b*dampingWeight b t s := mul_nonneg hb (exp_pos _).le
  have hK₀ := (abs_nonneg _).trans (hK t ⟨ht,le_rfl⟩)
  have hint : |∫ s in (0:ℝ)..t, b*dampingWeight b t s*M s| ≤ K := by
    calc
      _ ≤ ∫ s in (0:ℝ)..t, |b*dampingWeight b t s*M s| :=
        by simpa only [Real.norm_eq_abs] using
             (intervalIntegral.norm_integral_le_integral_norm (f := fun s => b*dampingWeight b t s*M s) (μ := volume) ht)
      _ ≤ ∫ s in (0:ℝ)..t, b*dampingWeight b t s*K := by
        apply intervalIntegral.integral_mono_on ht
        · exact (((hw.continuousOn.mul hM).abs).intervalIntegrable_of_Icc ht)
        · exact (hw.mul continuous_const).intervalIntegrable _ _
        · intro s hs
          rw [abs_mul, abs_of_nonneg (hw₀ s)]
          exact mul_le_mul_of_nonneg_left (hK s hs) (hw₀ s)
      _ ≤ K := by
        rw [intervalIntegral.integral_mul_const, dampingWeight_mass]
        nlinarith [mul_nonneg (exp_pos ((0-t)*b)).le hK₀,
          show dampingWeight b t 0 = exp ((0-t)*b) from rfl]
  exact (abs_sub _ _).trans (by linarith [hK t ⟨ht,le_rfl⟩])

end ParabolicKS
