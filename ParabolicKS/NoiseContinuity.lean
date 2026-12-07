module

public import ParabolicKS.PhaseRegularity
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open scoped BoundedContinuousFunction Topology

namespace ParabolicKS

private theorem bounded_integral_family {S E A : Type*} [PseudoMetricSpace S] [PseudoMetricSpace E]
    [MeasurableSpace A] (μ : Measure A) (f : S → A → ℝ) (q : E → A → ℝ) (G : A → ℝ)
    (hG : Integrable G μ) (hf : ∀ t,Measurable (f t)) (ht : ∀ a,Continuous (fun t => f t a))
    (hb : ∀ t a,|f t a|≤G a) (hq : ∀ x,Measurable (q x)) (hx : ∀ a,Continuous (fun x => q x a))
    (h₁ : ∀ x a,|q x a|≤1) :
    ∃ B : S → (E →ᵇ ℝ), Continuous B ∧ ∀ t x,B t x=∫ a,f t a*q x a ∂μ := by
  let g t x a := f t a*q x a
  have hg (t : S) (x : E) (a : A) : ‖g t x a‖≤G a := by
    change |f t a*q x a|≤_
    exact (abs_mul ..).le.trans ((mul_le_of_le_one_right (abs_nonneg _) (h₁ x a)).trans (hb t a))
  have hm (t : S) (x : E) : AEStronglyMeasurable (g t x) μ := ((hf t).mul (hq x)).aestronglyMeasurable
  have hI t x : Integrable (g t x) μ := hG.mono' (hm t x) (ae_of_all _ (hg t x))
  have hc t : Continuous (fun x => ∫ a,g t x a ∂μ) := continuous_of_dominated (hm t)
    (fun x => ae_of_all _ (hg t x)) hG (ae_of_all _ (fun a => continuous_const.mul (hx a)))
  let B t := BoundedContinuousFunction.ofNormedAddCommGroup _ (hc t) (∫ a,G a ∂μ)
    (fun x => norm_integral_le_of_norm_le hG (ae_of_all _ (hg t x)))
  refine ⟨B,continuous_iff_continuousAt.mpr (fun s => ?_),fun _ _ => rfl⟩
  let D (t : S) a := |f t a-f s a|
  have hmD t : AEStronglyMeasurable (D t) μ :=
    (continuous_abs.measurable.comp ((hf t).sub (hf s))).aestronglyMeasurable
  have hbd t a : ‖D t a‖≤2*G a := by
    change |(|f t a-f s a|)|≤_
    rw [abs_abs]
    exact (abs_sub ..).trans (by linarith [hb t a,hb s a])
  have hID t : Integrable (D t) μ := (hG.const_mul 2).mono' (hmD t) (ae_of_all _ (hbd t))
  have hD : Continuous (fun t => ∫ a,D t a ∂μ) := continuous_of_dominated hmD (fun t => ae_of_all _ (hbd t))
    (hG.const_mul 2) (ae_of_all _ (fun a => ((ht a).sub continuous_const).abs))
  have hzero : (∫ a,D s a ∂μ)=0 := by simp [D]
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [hD.continuousAt.eventually_lt_const (hzero ▸ hδ)] with t hsmall
  apply lt_of_le_of_lt _ hsmall
  apply (BoundedContinuousFunction.dist_le (integral_nonneg (fun _ => abs_nonneg _))).mpr
  intro x
  change |(∫ a,g t x a ∂μ)-(∫ a,g s x a ∂μ)| ≤ _
  rw [← integral_sub (hI t x) (hI s x)]
  change ‖∫ a,g t x a-g s x a ∂μ‖ ≤ ∫ a,D t a ∂μ
  apply norm_integral_le_of_norm_le (f := fun a => g t x a-g s x a) (hID t) (ae_of_all _ (fun a => ?_))
  change |f t a*q x a-f s a*q x a|≤_
  rw [← sub_mul,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (h₁ x a)

/-- Lemma 3.2, continuity in the uniform norm over the whole spatial domain.
The continuous representative agrees pointwise at all times and positions. -/
theorem continuous_spatial_noise {d N T χ R ε h} (hd : 2≤d) (hN : 2≤N) (hT : 0≤T)
    (hχ : 0≤χ) (hε : 0<ε) (hh : 0<h) (c : Continuum d T χ R) (mode : Convention) (X : Fin N → Path d T) :
    ∃ Z : Time T → (Space d →ᵇ ℝ), Continuous Z ∧ ∀ t x,Z t x=spatialNoise c mode ε h X t x := by
  obtain ⟨G,hG,hbound⟩ := dampedPhase_gaussian_majorant hd hN hT hχ hε hh c mode X
  let f (a : ℝ) (t : Time T) (ζ : Space d) := heatMultiplier h ζ*dampedPhase c mode ε X ζ a t
  let w (x ζ : Space d) := -(inner ℝ x ζ)
  have hf (a t) : Measurable (f a t) :=
    (show Measurable (heatMultiplier (d := d) h) by unfold heatMultiplier; fun_prop).mul (measurable_dampedPhase_frequency c mode X a t)
  have ht (a ζ) : Continuous (fun t => f a t ζ) := continuous_const.mul (continuous_dampedPhase hd hN hT hχ hε c mode X ζ a)
  have hb (a t ζ) : |f a t ζ|≤G ζ := hbound ζ a t
  obtain ⟨U,hU,hu⟩ := bounded_integral_family volume (f 0) (fun x ζ => cos (w x ζ)) G hG (hf _) (ht _) (hb _)
    (fun x => by dsimp [w]; fun_prop) (fun ζ => by dsimp [w]; fun_prop) (fun _ _ => abs_cos_le_one _)
  obtain ⟨V,hV,hv⟩ := bounded_integral_family volume (f (π/2)) (fun x ζ => sin (w x ζ)) G hG (hf _) (ht _) (hb _)
    (fun x => by dsimp [w]; fun_prop) (fun ζ => by dsimp [w]; fun_prop) (fun _ _ => abs_sin_le_one _)
  refine ⟨fun t => inversionConstant d • (U t+V t),by fun_prop,?_⟩
  intro t x
  change inversionConstant d*(U t x+V t x)=_
  rw [hu,hv,spatialNoise]
  congr 1
  have hI (a : ℝ) (q : Space d → ℝ) (hm : Measurable q) (hb' : ∀ ζ,|q ζ|≤1) : Integrable (fun ζ => f a t ζ*q ζ) :=
    hG.mono' ((hf a t).mul hm).aestronglyMeasurable (ae_of_all _ (fun ζ =>
      (abs_mul ..).le.trans ((mul_le_of_le_one_right (abs_nonneg _) (hb' ζ)).trans (hb a t ζ))))
  rw [← integral_add (hI 0 _ (by dsimp [w]; fun_prop) (fun _ => abs_cos_le_one _))
    (hI (π/2) _ (by dsimp [w]; fun_prop) (fun _ => abs_sin_le_one _))]
  apply integral_congr_ae (ae_of_all _ (fun ζ => ?_))
  rw [dampedPhase_offset hd hN hχ hε c mode X ζ (-(inner ℝ x ζ)) t]
  dsimp only [f,w]; ring

end ParabolicKS
