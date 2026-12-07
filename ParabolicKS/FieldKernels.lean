module

public import ParabolicKS.EmpiricalMeasure

@[expose] public section
noncomputable section
open MeasureTheory Set Real

namespace ParabolicKS

def gradientMassConstant (d : ℕ) := sqrt 8/(2*(2:ℝ)^(-(d:ℝ)/2))

theorem measurable_smoothMeasure {d} (μ : Measure (Space d)) [SFinite μ] (h : ℝ) :
    Measurable (smoothMeasure h μ) := by
  have hm : Measurable (fun z : Space d × Space d => heat d h (z.1-z.2)) := by unfold heat; fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

theorem smoothMeasure_bounds {d} (μ : Measure (Space d)) [IsFiniteMeasure μ] {h : ℝ}
    (hh : 0 < h) (x : Space d) :
    0 ≤ smoothMeasure h μ x ∧ smoothMeasure h μ x ≤ μ.real univ * (4*π*h)^(-(d:ℝ)/2) := by
  refine ⟨integral_nonneg (fun _ => (heat_pos d hh _).le),?_⟩
  have h := integral_mono (integrable_heat_translate_measure μ hh x) (integrable_const _)
    (fun y => heat_sup_bound hh (x-y))
  simpa only [smoothMeasure,integral_const,smul_eq_mul] using h

theorem integrable_smoothMeasure_smul {d} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure (Space d)) [IsFiniteMeasure μ] {h : ℝ} (hh : 0 < h)
    {g : Space d → E} (hg : Integrable g) :
    Integrable (fun z => smoothMeasure h μ z • g z) := by
  apply (hg.norm.const_mul (μ.real univ * (4*π*h)^(-(d:ℝ)/2))).mono'
    ((measurable_smoothMeasure μ h).aestronglyMeasurable.smul hg.aestronglyMeasurable)
  apply ae_of_all
  intro z
  change ‖smoothMeasure h μ z • g z‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (smoothMeasure_bounds μ hh z).1]
  exact mul_le_mul_of_nonneg_right (smoothMeasure_bounds μ hh z).2 (norm_nonneg _)

theorem gradient_against_bounded {d} {u D : ℝ} (hu : 0 < u) (hD : 0 ≤ D)
    {f : Space d → ℝ} (hf : ∀ᵐ z ∂volume, |f z| ≤ D) (x : Space d) :
    ‖∫ z, f z • gradHeat d u (x-z)‖ ≤ gradientMassConstant d/sqrt u*D := by
  have hI := ((gradHeat_integrable_norm_bound d hu).1.comp_sub_left x).norm.mul_const D
  have h := norm_integral_le_of_norm_le hI (f := fun z => f z • gradHeat d u (x-z)) (by
    filter_upwards [hf] with z hz
    rw [norm_smul,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_left hz (norm_nonneg _))
  rw [integral_mul_const,integral_sub_left_eq_self (fun z => ‖gradHeat d u z‖)] at h
  exact h.trans (mul_le_mul_of_nonneg_right (gradHeat_integrable_norm_bound d hu).2 hD)

theorem smoothed_history_difference {d} (μ ν : Measure (Space d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {u h D : ℝ} (hu : 0 < u) (hh : 0 < h) (hD : 0 ≤ D)
    (herr : ∀ z, |smoothMeasure h μ z-smoothMeasure h ν z| ≤ D) (x : Space d) :
    ‖(∫ y, gradHeat d (u+h) (x-y) ∂μ) - (∫ y, gradHeat d (u+h) (x-y) ∂ν)‖ ≤
      gradientMassConstant d/sqrt u*D := by
  have hI := (gradHeat_integrable_norm_bound d hu).1.comp_sub_left x
  rw [← smoothMeasure_gradient μ hu hh x,← smoothMeasure_gradient ν hu hh x,
    ← integral_sub (integrable_smoothMeasure_smul μ hh hI) (integrable_smoothMeasure_smul ν hh hI)]
  simp_rw [← sub_smul]
  exact gradient_against_bounded hu hD (ae_of_all _ herr) x

theorem continuum_history_source_bound {d T χ R} (c : Continuum d T χ R) {s u : ℝ}
    (hs : s ∈ Icc 0 T) (hu : 0 < u) (x : Space d) :
    ‖∫ y, c.density s y • gradHeat d u (x-y)‖ ≤ gradientMassConstant d/sqrt u*R :=
  gradient_against_bounded hu (densityLaw_bounds c hs).1 (densityLaw_bounds c hs).2.1 x

def commutatorConstant (d : ℕ) := sqrt 8/(2:ℝ)^(-(d:ℝ)/2)

/-- Quantitative failure of heat smoothing to commute with multiplication by the
continuum drift. It is local in space and works for atomic and continuous measures. -/
theorem heat_flux_commutator {d} (μ : Measure (Space d)) [IsFiniteMeasure μ] {h L : ℝ}
    (hh : 0 < h) (hL : 0 ≤ L) {b : Space d → Space d} (hbm : Measurable b) (hb : Integrable b μ)
    (hLip : ∀ x y, ‖b x-b y‖ ≤ L*‖x-y‖) (x : Space d) :
    ‖smoothFlux h μ b x - smoothMeasure h μ x • b x‖ ≤
      L*commutatorConstant d*sqrt h*smoothMeasure (2*h) μ x := by
  let g y := heat d h (x-y)
  have hg : Measurable g := by dsimp [g,heat]; fun_prop
  have h₁ : Integrable (fun y => g y • b y) μ := by
    apply (hb.norm.const_mul ((4*π*h)^(-(d:ℝ)/2))).mono' (hg.smul hbm).aestronglyMeasurable
    apply ae_of_all
    intro y
    change ‖g y • b y‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (heat_pos d hh _)]
    exact mul_le_mul_of_nonneg_right (heat_sup_bound hh _) (norm_nonneg _)
  have h₂ : Integrable (fun y => g y • b x) μ := (integrable_heat_translate_measure μ hh x).smul_const _
  change ‖(∫ y,g y • b y ∂μ)-(∫ y,g y ∂μ) • b x‖ ≤ _
  rw [← integral_smul_const, ← integral_sub h₁ h₂]
  have hpt (y : Space d) : ‖g y • b y-g y • b x‖ ≤ L*commutatorConstant d*sqrt h*heat d (2*h) (x-y) := by
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (heat_pos d hh _)]
    calc
      _ ≤ g y*(L*‖x-y‖) := mul_le_mul_of_nonneg_left (by simpa only [norm_sub_rev (b x),norm_sub_rev y] using hLip y x) (heat_pos d hh _).le
      _ = L*(‖x-y‖*heat d h (x-y)) := by dsimp [g]; ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (radius_mul_heat_le d hh (x-y)) hL
        simpa [commutatorConstant,mul_assoc] using h
  have hi := (integrable_heat_translate_measure μ (show 0<2*h by positivity) x).const_mul (L*commutatorConstant d*sqrt h)
  exact (norm_integral_le_of_norm_le hi (ae_of_all _ hpt)).trans_eq (integral_const_mul _ _)

end ParabolicKS
