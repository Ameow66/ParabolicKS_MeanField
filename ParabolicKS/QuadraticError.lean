module

public import ParabolicKS.ProjectedBrownian
public import Mathlib.Probability.Independence.Integration

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

namespace ParabolicKS

/-- In the square of a left-endpoint sum the mixed term integrates to zero.
Its first factor may depend on every particle path up to the left endpoint. -/
theorem centered_square_step {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Y} {G : Ω → ℝ} {v : ℝ≥0}
    (hind : IndepFun X G P) (hX : AEMeasurable X P) (hG : HasLaw G (gaussianReal 0 v) P)
    {a f : Y → ℝ} (ha : Measurable a) (hf : Measurable f) (hf1 : ∀ y, |f y| ≤ 1)
    (hprev : Integrable (fun ω => (a (X ω))^2) P) :
    let M := fun ω => a (X ω) + f (X ω)*((G ω)^2-(v:ℝ))
    Integrable (fun ω => (M ω)^2) P ∧
      (∫ ω, (M ω)^2 ∂P) ≤ (∫ ω, (a (X ω))^2 ∂P) +
        (2*(∫ z : ℝ, |z|^4 ∂gaussianReal 0 1)+2)*(v:ℝ)^2 := by
  let U (ω : Ω) := (G ω)^2-(v:ℝ)
  let A (ω : Ω) := a (X ω)
  let B (ω : Ω) := f (X ω)*U ω
  have hU : AEMeasurable U P := (hG.aemeasurable.pow_const (2:ℕ)).sub_const _
  have hA : AEMeasurable A P := ha.comp_aemeasurable hX
  have hB : AEMeasurable B P := (hf.comp_aemeasurable hX).mul hU
  have hiA : Integrable (fun ω => (A ω)^2) P := hprev
  obtain ⟨_,hmean,hiU,hU2⟩ := centered_square_moments hG
  have hpt (ω : Ω) : (B ω)^2 ≤ (U ω)^2 := by
    dsimp only [B]
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (hf1 (X ω)) 2)
  have hiB : Integrable (fun ω => (B ω)^2) P :=
    hiU.mono' (hB.pow_const (2:ℕ)).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (B ω))]
      exact hpt ω)
  have hcross : Integrable (fun ω => A ω*B ω) P := by
    refine (hprev.add hiB).mono' (hA.mul hB).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    change ‖A ω*B ω‖ ≤ (A ω)^2 + (B ω)^2
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> nlinarith [sq_nonneg (A ω+B ω),sq_nonneg (A ω-B ω),
      sq_nonneg (A ω),sq_nonneg (B ω)]
  have hcenter : (∫ ω, A ω*B ω ∂P) = 0 := by
    have h := hind.comp (ha.mul hf) (show Measurable (fun z : ℝ => z^2-(v:ℝ)) by fun_prop)
    have eq := IndepFun.integral_mul_eq_mul_integral h ((ha.mul hf).comp_aemeasurable hX).aestronglyMeasurable
      hU.aestronglyMeasurable
    simpa only [Function.comp_apply,Pi.mul_apply,mul_assoc,hmean,mul_zero,A,B,U] using eq
  have hdecomp : (fun ω => (A ω+B ω)^2) =
      fun ω => (A ω)^2 + 2*(A ω*B ω) + (B ω)^2 := by funext ω; ring
  have hmid : Integrable (fun ω => (A ω)^2+2*(A ω*B ω)) P := hiA.add (hcross.const_mul 2)
  change Integrable (fun ω => (A ω+B ω)^2) P ∧ _
  constructor
  · rw [hdecomp]
    exact (hprev.add (hcross.const_mul 2)).add hiB
  · change (∫ ω, (A ω+B ω)^2 ∂P) ≤ _
    rw [show (∫ ω, (A ω+B ω)^2 ∂P) = ∫ ω, (A ω)^2+2*(A ω*B ω)+(B ω)^2 ∂P
      from congrArg (fun F : Ω → ℝ => ∫ ω, F ω ∂P) hdecomp,
      integral_add hmid hiB,integral_add hiA (hcross.const_mul 2),
      integral_const_mul,hcenter,mul_zero,add_zero]
    exact add_le_add le_rfl ((integral_mono hiB hiU hpt).trans hU2)

end ParabolicKS
