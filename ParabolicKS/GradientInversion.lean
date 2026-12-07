module

public import ParabolicKS.HeatInversion
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology

namespace ParabolicKS

theorem integrable_multiplier_cos {d : ℕ} {h : ℝ} (hh : 0 < h) {f : Space d → ℝ}
    (hf : Measurable f) : Integrable (fun ζ => heatMultiplier h ζ*cos (f ζ)) := by
  have hg : Measurable (heatMultiplier (d := d) h) := by unfold heatMultiplier; fun_prop
  apply (integrable_heatMultiplier d hh).mono' (hg.mul hf.cos).aestronglyMeasurable
  apply ae_of_all
  intro ζ
  have hpos : 0 ≤ heatMultiplier h ζ := (exp_pos _).le
  change |heatMultiplier h ζ*cos (f ζ)| ≤ heatMultiplier h ζ
  rw [abs_mul,abs_of_nonneg hpos]
  exact mul_le_of_le_one_right hpos (abs_cos_le_one _)

theorem gradHeat_inversion {d : ℕ} {h : ℝ} (hh : 0 < h) (x v : Space d) :
    inner ℝ (gradHeat d h x) v =
      inversionConstant d*∫ ζ, -heatMultiplier h ζ*sin (inner ℝ x ζ)*inner ℝ v ζ := by
  let F (r : ℝ) (ζ : Space d) := heatMultiplier h ζ*cos (inner ℝ x ζ + r*inner ℝ v ζ)
  let G (r : ℝ) (ζ : Space d) := -heatMultiplier h ζ*sin (inner ℝ x ζ + r*inner ℝ v ζ)*inner ℝ v ζ
  let B (ζ : Space d) := (heatMultiplier h ζ*‖ζ‖)*‖v‖
  have hF (r : ℝ) : Integrable (F r) := integrable_multiplier_cos hh (by fun_prop)
  have hG : Measurable (G 0) := by dsimp [G,heatMultiplier]; fun_prop
  have hB : Integrable B := (heatMultiplier_first_moment (d := d) hh).1.mul_const _
  have hbound (ζ : Space d) (r : ℝ) : ‖G r ζ‖ ≤ B ζ := by
    have hpos : 0 ≤ heatMultiplier h ζ := (exp_pos _).le
    dsimp only [G,B]
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_neg,abs_of_nonneg hpos]
    calc
      _ ≤ heatMultiplier h ζ*(‖v‖*‖ζ‖) := mul_le_mul
        (mul_le_of_le_one_right hpos (abs_sin_le_one _)) (abs_real_inner_le_norm _ _)
        (abs_nonneg _) hpos
      _ = _ := by ring
  have hdiff (ζ : Space d) (r : ℝ) : HasDerivAt (fun u => F u ζ) (G r ζ) r := by
    have h := ((((hasDerivAt_id r).mul_const (inner ℝ v ζ)).const_add (inner ℝ x ζ)).cos).const_mul
      (heatMultiplier h ζ)
    convert! h using 1
    dsimp [G]; ring
  have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := (univ : Set ℝ))
    (μ := (volume : Measure (Space d))) (x₀ := (0:ℝ)) (F := F) (F' := G) (bound := B)
    Filter.univ_mem (Eventually.of_forall (fun r => (hF r).aestronglyMeasurable)) (hF 0)
    hG.aestronglyMeasurable (ae_of_all _ (fun ζ r _ => hbound ζ r)) hB
    (ae_of_all _ (fun ζ r _ => hdiff ζ r))
  have hinv (r : ℝ) : heat d h (x+r • v) = inversionConstant d*∫ ζ, F r ζ := by
    simpa [F,inner_add_left,real_inner_smul_left] using heat_inversion hh (x+r • v)
  have hline : HasDerivAt (fun r : ℝ => x+r • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have hphys := (hasFDerivAt_heat d h (x+(0:ℝ) • v)).comp_hasDerivAt (0:ℝ) hline
  have hphys' : HasDerivAt (fun r : ℝ => heat d h (x+r • v)) (inner ℝ (gradHeat d h x) v) 0 := by
    simpa [Function.comp_def,gradHeat,real_inner_smul_left] using hphys
  have hfour := hparam.2.const_mul (inversionConstant d)
  rw [show (fun r : ℝ => heat d h (x+r • v)) = (fun r => inversionConstant d*∫ ζ, F r ζ) from funext hinv] at hphys'
  simpa only [G,zero_mul,add_zero] using hphys'.unique hfour

end ParabolicKS
