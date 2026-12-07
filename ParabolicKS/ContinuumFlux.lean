module

public import ParabolicKS.FieldKernels
public import ParabolicKS.AbelKernel

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter

namespace ParabolicKS

def continuumFluxDiv {d T χ R} (c : Continuum d T χ R) (u s : ℝ) (x : Space d) :=
  ∫ y, c.density s y * inner ℝ (gradHeat d u (x-y)) (c.drift s y)

theorem measurable_continuumFluxDiv {d T χ R} {A : Type*} [MeasurableSpace A]
    (c : Continuum d T χ R) {s u : A → ℝ} (hs : Measurable s) (hu : Measurable u)
    {x : A → Space d} (hx : Measurable x) : Measurable (fun z => continuumFluxDiv c (u z) (s z) (x z)) := by
  have hg : Measurable (fun q : A × Space d => gradHeat d (u q.1) (x q.1-q.2)) := by
    unfold gradHeat heat; fun_prop
  have hsy : Measurable (fun q : A × Space d => (s q.1,q.2)) := (hs.comp measurable_fst).prodMk measurable_snd
  have hρ := c.density_meas.comp hsy
  have hb := c.drift_meas.comp hsy
  have hi : Continuous (fun q : Space d × Space d => inner ℝ q.1 q.2) := by fun_prop
  exact ((hρ.mul (hi.measurable.comp (hg.prodMk hb))).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem continuumFluxDiv_law {d T χ R} (c : Continuum d T χ R) {s : ℝ} (hs : s ∈ Icc 0 T)
    (u : ℝ) (x : Space d) : continuumFluxDiv c u s x =
      ∫ y, inner ℝ (gradHeat d u (x-y)) (c.drift s y) ∂densityLaw (c.density s) := by
  rw [densityLaw_integral c hs]; rfl

theorem continuumFluxDiv_bound {d T χ R} (c : Continuum d T χ R) {s u : ℝ}
    (hs : s ∈ Icc 0 T) (hu : 0 < u) (x : Space d) :
    |continuumFluxDiv c u s x| ≤ R^2*gradientMassConstant d*halfKernel u := by
  have hR := densityLaw_bounds c hs
  have hi := ((gradHeat_integrable_norm_bound d hu).1.comp_sub_left x).norm.const_mul (R^2)
  have hpt : ∀ᵐ y ∂volume, ‖c.density s y*inner ℝ (gradHeat d u (x-y)) (c.drift s y)‖ ≤
      R^2*‖gradHeat d u (x-y)‖ := by
    filter_upwards [hR.2.1] with y hy
    rw [Real.norm_eq_abs,abs_mul]
    calc
      _ ≤ R*(‖gradHeat d u (x-y)‖*R) := mul_le_mul hy
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hR.2.2.1 y) (norm_nonneg _))) (abs_nonneg _) hR.1
      _ = _ := by ring
  have hin := norm_integral_le_of_norm_le hi hpt
  rw [integral_const_mul,integral_sub_left_eq_self (fun z => ‖gradHeat d u z‖)] at hin
  calc
    _ ≤ _ := hin
    _ ≤ R^2*(gradientMassConstant d/sqrt u) := mul_le_mul_of_nonneg_left (gradHeat_integrable_norm_bound d hu).2 (sq_nonneg _)
    _ = _ := by rw [halfKernel_inv_sqrt hu.le]; ring

theorem heat_symm {d} (u : ℝ) (x y : Space d) : heat d u (x-y)=heat d u (y-x) := by
  unfold heat; rw [norm_sub_rev]

theorem gradHeat_antisymm {d} (u : ℝ) (x y : Space d) : gradHeat d u (x-y) = -gradHeat d u (y-x) := by
  simp only [gradHeat,heat_symm u x y, ← smul_neg,neg_sub]

theorem gradHeat_semigroup_reverse {d} {u h : ℝ} (hu : 0 < u) (hh : 0 < h) (x y : Space d) :
    (∫ z, heat d h (x-z) • gradHeat d u (z-y)) = gradHeat d (u+h) (x-y) := by
  calc
    _ = ∫ z, -(heat d h (z-x) • gradHeat d u (y-z)) := by
      apply integral_congr_ae; apply ae_of_all; intro z
      change heat d h (x-z) • gradHeat d u (z-y) = -(heat d h (z-x) • gradHeat d u (y-z))
      rw [heat_symm h x z,gradHeat_antisymm u z y,smul_neg]
    _ = _ := by rw [integral_neg,gradHeat_semigroup_translate hu hh,gradHeat_antisymm (u+h) x y]

/-- Heat smoothing the raw divergence of a finite vector flux, with the integrability
needed for the time-dependent mild identity supplied separately. -/
theorem heat_rawFlux {d} (μ : Measure (Space d)) [IsFiniteMeasure μ] {h u : ℝ}
    (hh : 0 < h) (hu : 0 < u) {b : Space d → Space d} (hbm : Measurable b) (hb : Integrable b μ)
    (x : Space d) :
    (∫ z, heat d h (x-z)*(∫ y, inner ℝ (gradHeat d u (z-y)) (b y) ∂μ)) =
      ∫ y, inner ℝ (gradHeat d (u+h) (x-y)) (b y) ∂μ := by
  let H (z : Space d) := heat d h (x-z)
  let G (z y : Space d) := gradHeat d u (z-y)
  let B := (4*π*u)^(-(d:ℝ)/2)/sqrt u
  have hH : Measurable H := by unfold H heat; fun_prop
  have hiH : Integrable H := (integrable_heat d hh).comp_sub_left x
  have hG : Measurable (Function.uncurry G) := by unfold Function.uncurry G gradHeat heat; fun_prop
  have hB (z y : Space d) : ‖G z y‖ ≤ B := norm_gradHeat_le d hu _
  let F (q : Space d × Space d) := H q.1*inner ℝ (G q.1 q.2) (b q.2)
  have hm : Measurable F := by
    have hi : Continuous (fun q : Space d × Space d => inner ℝ q.1 q.2) := by fun_prop
    exact (hH.comp measurable_fst).mul (hi.measurable.comp (hG.prodMk (hbm.comp measurable_snd)))
  have hbound (q : Space d × Space d) : |F q| ≤ (H q.1*B)*‖b q.2‖ := by
    change |H q.1*inner ℝ (G q.1 q.2) (b q.2)| ≤ _
    rw [abs_mul, abs_of_pos (heat_pos d hh _),mul_assoc]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (hB _ _) (norm_nonneg _))) (heat_pos d hh _).le
  have hip : Integrable F (volume.prod μ) := ((hiH.mul_const B).mul_prod hb.norm).mono'
    hm.aestronglyMeasurable (ae_of_all _ hbound)
  have hi (y : Space d) : Integrable (fun z => H z • G z y) := by
    have hgy : Measurable (fun z => G z y) := by dsimp [G,gradHeat,heat]; fun_prop
    have hm' : Measurable (fun z => H z • G z y) := hH.smul hgy
    apply (hiH.mul_const B).mono' hm'.aestronglyMeasurable
    exact ae_of_all _ fun z => by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (heat_pos d hh _)]; exact mul_le_mul_of_nonneg_left (hB _ _) (heat_pos d hh _).le
  have hy (y : Space d) : (∫ z, F (z,y)) = inner ℝ (gradHeat d (u+h) (x-y)) (b y) := by
    have he := integral_inner (𝕜 := ℝ) (hi y) (b y)
    simp only [real_inner_smul_right,H,G,gradHeat_semigroup_reverse hu hh] at he
    simpa only [F,G,H,real_inner_comm (b y)] using he
  change (∫ z, H z*∫ y, inner ℝ (G z y) (b y) ∂μ) = _
  simp_rw [← integral_const_mul,← hy]
  exact integral_integral_swap (f := fun z y => F (z,y)) hip

end ParabolicKS
