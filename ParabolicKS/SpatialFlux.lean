module

public import ParabolicKS.ContinuumMild

@[expose] public section
noncomputable section
open MeasureTheory Set Real

namespace ParabolicKS

def cloudFlux {d N T χ R} (c : Continuum d T χ R) (mode : Convention) (ε h : ℝ)
    (X : Fin N → Path d T) (s : ℝ) (x : Space d) :=
  (N:ℝ)⁻¹ • ∑ i, heat d h (x-atTime (X i) s) • driftAlong c mode ε X i s

theorem cloudFlux_projection {d N T χ R} (c : Continuum d T χ R) (mode : Convention) (ε : ℝ)
    {h u : ℝ} (hh : 0 < h) (hu : 0 < u) (X : Fin N → Path d T) (s : ℝ) (x : Space d) :
    Integrable (fun z => inner ℝ (gradHeat d u (x-z)) (cloudFlux c mode ε h X s z)) ∧
      (∫ z, inner ℝ (gradHeat d u (x-z)) (cloudFlux c mode ε h X s z)) =
        smoothedEmpiricalFluxDiv c mode ε (u+h) X s x := by
  let Y i := atTime (X i) s
  let b i := driftAlong c mode ε X i s
  let G (z : Space d) := gradHeat d u (x-z)
  let F (i : Fin N) (z : Space d) := heat d h (z-Y i) • G z
  have hg : Integrable G := (gradHeat_integrable_norm_bound d hu).1.comp_sub_left x
  have hf (i : Fin N) : Integrable (F i) := by
    apply (hg.norm.const_mul ((4*π*h)^(-(d:ℝ)/2))).mono' (by dsimp [F,G,heat,gradHeat]; fun_prop)
    exact ae_of_all _ (fun z => by
      change ‖heat d h (z-Y i) • G z‖ ≤ _
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (heat_pos d hh _)]
      exact mul_le_mul_of_nonneg_right (heat_sup_bound hh _) (norm_nonneg _))
  have hi (i : Fin N) : Integrable (fun z => inner ℝ (b i) (F i z)) := (hf i).const_inner _
  have he (z : Space d) : inner ℝ (G z) (cloudFlux c mode ε h X s z) =
      (N:ℝ)⁻¹*∑ i, inner ℝ (b i) (F i z) := by
    simp only [cloudFlux,real_inner_smul_right,inner_sum,F,real_inner_comm (G z),Y,b]
  have hI : Integrable (fun z => (N:ℝ)⁻¹*∑ i, inner ℝ (b i) (F i z)) :=
    (integrable_finsetSum Finset.univ (fun i _ => hi i)).const_mul _
  change Integrable (fun z => inner ℝ (G z) (cloudFlux c mode ε h X s z)) ∧ _
  constructor
  · exact hI.congr (ae_of_all _ (fun z => (he z).symm))
  · change (∫ z, inner ℝ (G z) (cloudFlux c mode ε h X s z)) = _
    simp_rw [he,integral_const_mul,integral_finsetSum Finset.univ (fun i _ => hi i),integral_inner (hf _) _]
    simp only [F,G,gradHeat_semigroup_translate hu hh,smoothedEmpiricalFluxDiv,Y,b,real_inner_comm (driftAlong _ _ _ _ _ _)]

theorem smoothFlux_integrable_projection {d} (μ : Measure (Space d)) [IsFiniteMeasure μ] {h u : ℝ}
    (hh : 0 < h) (hu : 0 < u) {b : Space d → Space d} (hbm : Measurable b) (hb : Integrable b μ)
    (x : Space d) : Integrable (fun z => inner ℝ (gradHeat d u (x-z)) (smoothFlux h μ b z)) := by
  let B := (4*π*h)^(-(d:ℝ)/2)*(∫ y, ‖b y‖ ∂μ)
  have hF (z : Space d) : ‖smoothFlux h μ b z‖ ≤ B := by
    have hpt (y : Space d) : ‖heat d h (z-y) • b y‖ ≤ (4*π*h)^(-(d:ℝ)/2)*‖b y‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (heat_pos d hh _)]
      exact mul_le_mul_of_nonneg_right (heat_sup_bound hh _) (norm_nonneg _)
    exact (norm_integral_le_of_norm_le (μ := μ) (hb.norm.const_mul _) (ae_of_all _ hpt)).trans_eq (integral_const_mul _ _)
  have hprod : Measurable (fun q : Space d × Space d => heat d h (q.1-q.2) • b q.2) := by unfold heat; fun_prop
  have hm : Measurable (smoothFlux h μ b) := (hprod.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hg : Measurable (fun z => gradHeat d u (x-z)) := by unfold gradHeat heat; fun_prop
  have hinner : Continuous (fun q : Space d × Space d => inner ℝ q.1 q.2) := by fun_prop
  apply (((gradHeat_integrable_norm_bound d hu).1.comp_sub_left x).norm.mul_const B).mono'
    (hinner.measurable.comp (hg.prodMk hm)).aestronglyMeasurable
  exact ae_of_all _ (fun z => (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hF z) (norm_nonneg _)))

theorem raw_divergence_difference {d N T χ R} (c : Continuum d T χ R) (mode : Convention)
    (ε : ℝ) {h u K : ℝ} (hh : 0 < h) (hu : 0 < u) (X : Fin N → Path d T) {s : ℝ} (hs : s ∈ Icc 0 T)
    (hK : 0 ≤ K) (hflux : ∀ z, ‖cloudFlux c mode ε h X s z -
      smoothFlux h (densityLaw (c.density s)) (c.drift s) z‖ ≤ K) (x : Space d) :
    |smoothedEmpiricalFluxDiv c mode ε (u+h) X s x-continuumFluxDiv c (u+h) s x| ≤
      gradientMassConstant d*halfKernel u*K := by
  let μ := densityLaw (c.density s)
  let : IsProbabilityMeasure μ := densityLaw_prob c hs
  have hb : Measurable (c.drift s) := c.drift_meas.comp ((measurable_const (a := s)).prodMk measurable_id)
  have hi := drift_integrable_densityLaw c hs
  have hc := cloudFlux_projection c mode ε hh hu X s x
  rw [← hc.2,continuumFluxDiv_law c hs,← smoothFlux_gradient μ hu hh hb hi x,
    ← integral_sub hc.1 (smoothFlux_integrable_projection μ hh hu hb hi x)]
  let G (z : Space d) := gradHeat d u (x-z)
  have hpt (z : Space d) : |inner ℝ (G z) (cloudFlux c mode ε h X s z)-inner ℝ (G z) (smoothFlux h μ (c.drift s) z)| ≤ ‖G z‖*K := by
    rw [← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hflux _) (norm_nonneg _))
  have hI := ((gradHeat_integrable_norm_bound d hu).1.comp_sub_left x).norm.mul_const K
  have H := norm_integral_le_of_norm_le hI (f := fun z => inner ℝ (G z) (cloudFlux c mode ε h X s z)-inner ℝ (G z) (smoothFlux h μ (c.drift s) z)) (ae_of_all _ hpt)
  rw [integral_mul_const,integral_sub_left_eq_self (fun z => ‖gradHeat d u z‖)] at H
  exact H.trans ((mul_le_mul_of_nonneg_right (gradHeat_integrable_norm_bound d hu).2 hK).trans_eq (by rw [halfKernel_inv_sqrt hu.le]; unfold gradientMassConstant; ring))

end ParabolicKS
