module

public import ParabolicKS.GradientInversion
public import ParabolicKS.ContinuousDamping
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology

namespace ParabolicKS

theorem heatMultiplier_damping {d : ℕ} (h t r : ℝ) (ζ : Space d) :
    heatMultiplier h ζ*dampingWeight (‖ζ‖^2) t r = heatMultiplier (h+t-r) ζ := by
  unfold heatMultiplier dampingWeight
  rw [← exp_add]; congr 1; ring

def driftFourierTerm {d : ℕ} (h t : ℝ) (Y b : ℝ → Space d) (x : Space d) (r : ℝ) (ζ : Space d) :=
  -heatMultiplier (h+t-r) ζ*sin (inner ℝ (x-Y r) ζ)*inner ℝ (b r) ζ

/-- Fubini with the time-restricted physical drift. The integrable majorant is the
product of its time norm and the first Gaussian frequency moment. -/
theorem driftFourierTerm_product {d : ℕ} {h t : ℝ} (hh : 0 < h) {Y b : ℝ → Space d}
    (hY : Measurable Y) (hb : Measurable b) (hI : IntegrableOn b (Ioc 0 t)) (x : Space d) :
    Integrable (Function.uncurry (driftFourierTerm h t Y b x))
      ((volume.restrict (Ioc 0 t)).prod (volume : Measure (Space d))) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 t)
  have hB := hI.norm.mul_prod (heatMultiplier_first_moment (d := d) hh).1
  have hm : Measurable (Function.uncurry (driftFourierTerm h t Y b x)) := by
    unfold Function.uncurry driftFourierTerm heatMultiplier
    have hy : Measurable (fun q : ℝ × Space d => Y q.1) := hY.comp measurable_fst
    have hd : Measurable (fun q : ℝ × Space d => b q.1) := hb.comp measurable_fst
    have hi : Continuous (fun q : Space d × Space d => inner ℝ q.1 q.2) := by fun_prop
    have h₁ := hi.measurable.comp (((measurable_const (a := x)).sub hy).prodMk measurable_snd)
    have h₂ := hi.measurable.comp (hd.prodMk measurable_snd)
    exact ((by fun_prop : Measurable (fun q : ℝ × Space d => -exp (-(h+t-q.1)*‖q.2‖^2)))).mul
      h₁.sin |>.mul h₂
  have htμ : ∀ᵐ r ∂μ, r ∈ Ioc 0 t := ae_restrict_mem measurableSet_Ioc
  apply hB.mono' hm.aestronglyMeasurable
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := (volume : Measure (Space d)))).tendsto_ae htμ] with z hz
  have hlt : heatMultiplier (h+t-z.1) z.2 ≤ heatMultiplier h z.2 := by
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by linarith [hz.2]) (sq_nonneg _)
  have hpos : 0 ≤ heatMultiplier (h+t-z.1) z.2 := (exp_pos _).le
  change |-heatMultiplier (h+t-z.1) z.2 * sin _ * inner ℝ (b z.1) z.2| ≤ _
  rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg hpos]
  calc
    _ ≤ heatMultiplier h z.2*(‖b z.1‖*‖z.2‖) :=
      mul_le_mul ((mul_le_of_le_one_right hpos (abs_sin_le_one _)).trans hlt)
        (abs_real_inner_le_norm _ _) (abs_nonneg _) (exp_pos _).le
    _ = _ := by ring

theorem driftFourierTerm_inversion {d : ℕ} {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t)
    {Y b : ℝ → Space d} (hY : Measurable Y) (hb : Measurable b) (hI : IntegrableOn b (Ioc 0 t))
    (x : Space d) :
    Integrable (fun ζ => ∫ r in (0:ℝ)..t, driftFourierTerm h t Y b x r ζ) ∧
    inversionConstant d*(∫ ζ, ∫ r in (0:ℝ)..t, driftFourierTerm h t Y b x r ζ) =
      ∫ r in (0:ℝ)..t, inner ℝ (gradHeat d (h+t-r) (x-Y r)) (b r) := by
  have hprod := driftFourierTerm_product hh hY hb hI x
  simp_rw [intervalIntegral.integral_of_le ht]
  refine ⟨hprod.integral_prod_right,?_⟩
  rw [← integral_integral_swap hprod, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  exact (gradHeat_inversion (by linarith [hr.2] : 0<h+t-r) (x-Y r) (b r)).symm

end ParabolicKS
