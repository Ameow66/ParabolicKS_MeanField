module

public import ParabolicKS.HeatSemigroup
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section
noncomputable section
open MeasureTheory Set Real

namespace ParabolicKS

def smoothMeasure {d} (h : ℝ) (μ : Measure (Space d)) (x : Space d) :=
  ∫ y, heat d h (x-y) ∂μ

def smoothFlux {d} (h : ℝ) (μ : Measure (Space d)) (b : Space d → Space d) (x : Space d) :=
  ∫ y, heat d h (x-y) • b y ∂μ

theorem heat_sup_bound {d} {h : ℝ} (hh : 0 < h) (x : Space d) :
    heat d h x ≤ (4*π*h)^(-(d:ℝ)/2) := by
  unfold heat
  apply mul_le_of_le_one_right (by positivity)
  exact exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))

theorem integrable_heat_translate_measure {d} (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {h : ℝ} (hh : 0 < h) (x : Space d) : Integrable (fun y => heat d h (x-y)) μ := by
  apply (integrable_const ((4*π*h)^(-(d:ℝ)/2))).mono' (by unfold heat; fun_prop)
  exact ae_of_all _ fun y => by simpa only [Real.norm_eq_abs,abs_of_pos (heat_pos d hh _)] using heat_sup_bound hh (x-y)

theorem heat_semigroup_translate {d} {u h : ℝ} (hu : 0 < u) (hh : 0 < h) (x y : Space d) :
    (∫ z, heat d h (z-y)*heat d u (x-z)) = heat d (u+h) (x-y) := by
  have he (z : Space d) : x-z=(x-y)-(z-y) := by abel
  have heq : (fun z => heat d h (z-y)*heat d u (x-z)) = (fun z => heat d u ((x-y)-(z-y))*heat d h (z-y)) :=
    funext (fun z => by rw [← he z,mul_comm])
  rw [heq]
  exact (integral_sub_right_eq_self (fun z => heat d u ((x-y)-z)*heat d h z) y).trans
    (heat_semigroup hu hh (x-y))

theorem gradHeat_semigroup_translate {d} {u h : ℝ} (hu : 0 < u) (hh : 0 < h) (x y : Space d) :
    (∫ z, heat d h (z-y) • gradHeat d u (x-z)) = gradHeat d (u+h) (x-y) := by
  have he (z : Space d) : x-z=(x-y)-(z-y) := by abel
  rw [show (fun z => heat d h (z-y) • gradHeat d u (x-z)) =
    (fun z => heat d h (z-y) • gradHeat d u ((x-y)-(z-y))) from funext (fun z => by rw [← he z])]
  exact (integral_sub_right_eq_self (fun z => heat d h z • gradHeat d u ((x-y)-z)) y).trans
    (gradHeat_semigroup hu hh (x-y))

theorem smoothed_measure_interchange {d} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure (Space d)) [IsFiniteMeasure μ] {h : ℝ} (hh : 0 < h)
    {g : Space d → E} (hgm : Measurable g) (hgi : Integrable g) :
    (∫ z, smoothMeasure h μ z • g z) = ∫ y, ∫ z, heat d h (z-y) • g z ∂volume ∂μ := by
  let F (z : Space d × Space d) := heat d h (z.2-z.1) • g z.2
  have hm : Measurable F := by dsimp [F,heat]; fun_prop
  have hi : Integrable F (μ.prod volume) := by
    apply ((hgi.norm.const_mul ((4*π*h)^(-(d:ℝ)/2))).comp_snd (μ := μ)).mono' hm.aestronglyMeasurable
    apply ae_of_all
    intro z
    change ‖heat d h (z.2-z.1) • g z.2‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (heat_pos d hh _)]
    exact mul_le_mul_of_nonneg_right (heat_sup_bound hh _) (norm_nonneg _)
  have he := (integral_integral_swap (f := fun y z => F (y,z)) hi).symm
  simpa only [F,smoothMeasure,integral_smul_const] using he

theorem smoothMeasure_heat {d} (μ : Measure (Space d)) [IsFiniteMeasure μ] {u h : ℝ}
    (hu : 0 < u) (hh : 0 < h) (x : Space d) :
    (∫ z, smoothMeasure h μ z*heat d u (x-z)) = smoothMeasure (u+h) μ x := by
  have h := smoothed_measure_interchange μ hh (g := fun z => heat d u (x-z))
    (by unfold heat; fun_prop) ((integrable_heat d hu).comp_sub_left x)
  simpa only [smul_eq_mul,heat_semigroup_translate hu hh,smoothMeasure] using h

theorem smoothMeasure_gradient {d} (μ : Measure (Space d)) [IsFiniteMeasure μ] {u h : ℝ}
    (hu : 0 < u) (hh : 0 < h) (x : Space d) :
    (∫ z, smoothMeasure h μ z • gradHeat d u (x-z)) = ∫ y, gradHeat d (u+h) (x-y) ∂μ := by
  have h := smoothed_measure_interchange μ hh (g := fun z => gradHeat d u (x-z))
    (by unfold gradHeat heat; fun_prop) ((gradHeat_integrable_norm_bound d hu).1.comp_sub_left x)
  simpa only [gradHeat_semigroup_translate hu hh] using h

theorem smoothFlux_gradient {d} (μ : Measure (Space d)) [IsFiniteMeasure μ] {u h : ℝ}
    (hu : 0 < u) (hh : 0 < h) {b : Space d → Space d} (hbm : Measurable b) (hb : Integrable b μ)
    (x : Space d) :
    (∫ z, inner ℝ (gradHeat d u (x-z)) (smoothFlux h μ b z)) =
      ∫ y, inner ℝ (gradHeat d (u+h) (x-y)) (b y) ∂μ := by
  let H := heat d h
  let G (z : Space d) := gradHeat d u (x-z)
  let B := (4*π*h)^(-(d:ℝ)/2)
  have hB (z : Space d) : H z ≤ B := heat_sup_bound hh z
  have hpos (z : Space d) : 0 < H z := heat_pos d hh z
  have hG : Measurable G := by dsimp [G,gradHeat,heat]; fun_prop
  have hiG : Integrable G := (gradHeat_integrable_norm_bound d hu).1.comp_sub_left x
  have hH : Measurable H := by change Measurable (fun z : Space d => _*exp (-(‖z‖^2)/(4*h))); fun_prop
  let F (q : Space d × Space d) := H (q.2-q.1)*inner ℝ (G q.2) (b q.1)
  have hm : Measurable F := by
    have hi : Continuous (fun q : Space d × Space d => inner ℝ q.1 q.2) := by fun_prop
    exact (hH.comp (measurable_snd.sub measurable_fst)).mul
      (hi.measurable.comp ((hG.comp measurable_snd).prodMk (hbm.comp measurable_fst)))
  have hip : Integrable F (μ.prod volume) := by
    apply ((hb.norm.const_mul B).mul_prod hiG.norm).mono' hm.aestronglyMeasurable
    apply ae_of_all
    intro z
    change |H (z.2-z.1)*inner ℝ (G z.2) (b z.1)| ≤ _
    rw [abs_mul,abs_of_pos (hpos _)]
    exact (mul_le_mul (hB _) (abs_real_inner_le_norm _ _) (abs_nonneg _) ((hpos 0).le.trans (hB 0))).trans_eq
      (by ring)
  have hi₁ (z : Space d) : Integrable (fun y => H (z-y) • b y) μ := by
    apply (hb.norm.const_mul B).mono' ((hH.comp (measurable_const.sub measurable_id)).smul hbm).aestronglyMeasurable
    exact ae_of_all _ fun y => by
      change ‖H (z-y) • b y‖ ≤ _
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hpos _)]; exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
  have hi₂ (y : Space d) : Integrable (fun z => H (z-y) • G z) := by
    apply (hiG.norm.const_mul B).mono' ((hH.comp (measurable_id.sub measurable_const)).smul hG).aestronglyMeasurable
    exact ae_of_all _ fun z => by
      change ‖H (z-y) • G z‖ ≤ _
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hpos _)]; exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
  have he₁ (z : Space d) : inner ℝ (G z) (smoothFlux h μ b z) = ∫ y, F (y,z) ∂μ := by
    have he := (innerSL ℝ (G z)).integral_comp_comm (hi₁ z)
    simpa [F,H,smoothFlux,real_inner_smul_right] using he.symm
  have he₂ (y : Space d) : (∫ z, F (y,z)) = inner ℝ (gradHeat d (u+h) (x-y)) (b y) := by
    have he := integral_inner (𝕜 := ℝ) (hi₂ y) (b y)
    rw [real_inner_comm (b y) (gradHeat d (u+h) (x-y))]
    simpa only [real_inner_smul_right,real_inner_comm (b y),F,H,G,gradHeat_semigroup_translate hu hh] using he
  change (∫ z, inner ℝ (G z) (smoothFlux h μ b z)) = _
  simp_rw [he₁, ← he₂]
  exact (integral_integral_swap (f := fun y z => F (y,z)) hip).symm

end ParabolicKS
