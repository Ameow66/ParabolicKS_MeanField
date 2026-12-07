module

public import ParabolicKS.AdaptedPaths

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

namespace ParabolicKS

private theorem gaussian_sum_law {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {v : ι → ℝ≥0}
    (hi : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 (v i)) P)
    (s : Finset ι) : HasLaw (∑ i ∈ s, X i) (gaussianReal 0 (∑ i ∈ s, v i)) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,gaussianReal_zero_var]
    exact ⟨aemeasurable_const, by change P.map (fun _ => (0:ℝ)) = _; simp⟩
  | insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj]
    have h := (hi.indepFun_finsetSum_of_notMem₀ (fun i => (hlaw i).aemeasurable) hj).symm
    exact ⟨(hlaw j).aemeasurable.add ih.aemeasurable,
      by simpa only [zero_add] using gaussianReal_add_gaussianReal_of_indepFun h (hlaw j) ih⟩

def projectedIncrement {d N Ω} [MeasurableSpace Ω] {P : Measure Ω} {ρ₀}
    (D : Drivers d N P ρ₀) (i : Fin N) (ζ : Space d) (s t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ k, ζ k*(D.motion i t ω k-D.motion i s ω k)

theorem projectedIncrement_law {d N Ω} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ρ₀} (D : Drivers d N P ρ₀) (i : Fin N) (ζ : Space d) (s t : ℝ≥0) :
    HasLaw (projectedIncrement D i ζ s t)
      (gaussianReal 0 (squaredWeight ‖ζ‖ * nndist (t:ℝ) (s:ℝ))) P := by
  let g (k : Fin d) (w : ℝ≥0 → ℝ) := ζ k*(w t-w s)
  let X (k : Fin d) (ω : Ω) := g k (fun v => D.motion i v ω k)
  have hI := iIndepFun.precomp (g := fun k : Fin d => (i,k)) (fun _ _ h => congrArg Prod.snd h)
    D.noise_indep
  have hX : iIndepFun X P := hI.comp g (fun k => by dsimp [g]; fun_prop)
  have hlaw (k : Fin d) : HasLaw (X k)
      (gaussianReal 0 (squaredWeight (ζ k)*nndist (t:ℝ) (s:ℝ))) P := by
    let inc (ω : Ω) : ℝ := D.motion i t ω k-D.motion i s ω k
    have hinc : HasLaw inc (gaussianReal 0 (nndist (t:ℝ) (s:ℝ))) P :=
      (D.brownian i k).toIsPreBrownianReal.hasLaw_sub t s
    have hh := gaussianReal_const_mul hinc (ζ k)
    rw [mul_zero] at hh
    exact hh
  have hsum : ∑ k, squaredWeight (ζ k)*nndist (t:ℝ) (s:ℝ) =
      squaredWeight ‖ζ‖*nndist (t:ℝ) (s:ℝ) := by
    rw [← Finset.sum_mul]
    congr 1
    apply NNReal.eq
    change ((∑ k, squaredWeight (ζ k) : ℝ≥0):ℝ) = ‖ζ‖^2
    rw [NNReal.coe_sum,EuclideanSpace.real_norm_sq_eq]
    rfl
  have h := gaussian_sum_law hX hlaw Finset.univ
  rw [hsum] at h
  apply h.congr
  exact ae_of_all _ fun ω => by simp [projectedIncrement,Finset.sum_apply,X,g]

theorem gaussian_second_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {v : ℝ≥0} (h : HasLaw Y (gaussianReal 0 v) P) :
    (∫ ω, (Y ω)^2 ∂P) = v := by
  have hvar := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral (X := fun x : ℝ => x) aemeasurable_id] at hvar
  simp only [integral_id_gaussianReal,sub_zero] at hvar
  exact (h.integral_comp (f := fun x : ℝ => x^2) (by fun_prop)).trans hvar

/-- Scaling of all absolute moments, including the degenerate zero increment. -/
theorem gaussian_abs_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {v : ℝ≥0} (h : HasLaw Y (gaussianReal 0 v) P) (n : ℕ) :
    Integrable (fun ω => |Y ω|^n) P ∧
      (∫ ω, |Y ω|^n ∂P) = (sqrt (v:ℝ))^n * ∫ z : ℝ, |z|^n ∂gaussianReal 0 1 := by
  have hi (w : ℝ≥0) : Integrable (fun z : ℝ => |z|^n) (gaussianReal 0 w) := by
    simpa only [id_eq,Real.norm_eq_abs] using
      (memLp_id_gaussianReal' (μ := 0) (v := w) (n : ℝ≥0∞) (by simp)).integrable_norm_pow'
  have hz : HasLaw (fun z : ℝ => sqrt (v:ℝ)*z) (gaussianReal 0 v) (gaussianReal 0 1) := by
    have hh := gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) (sqrt (v:ℝ))
    simpa only [mul_zero,id_eq,mul_one,show NNReal.mk ((sqrt (v:ℝ))^2) (sq_nonneg _) = v
      from NNReal.eq (sq_sqrt v.coe_nonneg)] using hh
  refine ⟨h.integrable_comp (hi _), ?_⟩
  refine (h.integral_comp (f := fun x : ℝ => |x|^n) (by fun_prop)).trans ?_
  refine (hz.integral_comp (f := fun x : ℝ => |x|^n) (by fun_prop)).symm.trans ?_
  simp only [Function.comp_apply,abs_mul,abs_of_nonneg (sqrt_nonneg _),mul_pow,integral_const_mul]

/-- The centered quadratic correction has mean zero and variance of order v².
The numerical constant is common to all Gaussian increments. -/
theorem centered_square_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {v : ℝ≥0} (h : HasLaw Y (gaussianReal 0 v) P) :
    Integrable (fun ω => (Y ω)^2-(v:ℝ)) P ∧
      (∫ ω, (Y ω)^2-(v:ℝ) ∂P) = 0 ∧
      Integrable (fun ω => ((Y ω)^2-(v:ℝ))^2) P ∧
      (∫ ω, ((Y ω)^2-(v:ℝ))^2 ∂P) ≤
        (2*(∫ z : ℝ, |z|^4 ∂gaussianReal 0 1)+2)*(v:ℝ)^2 := by
  have h₂ : Integrable (fun ω => (Y ω)^2) P := by simpa using (gaussian_abs_moment h 2).1
  obtain ⟨h₄,hm₄⟩ := gaussian_abs_moment h 4
  have hi := (h₄.const_mul 2).add (integrable_const (2*(v:ℝ)^2))
  have hb (ω : Ω) : ‖((Y ω)^2-(v:ℝ))^2‖ ≤ 2*|Y ω|^4+2*(v:ℝ)^2 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),show |Y ω|^4=(Y ω)^4 by
      rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,sq_abs]]
    nlinarith [sq_nonneg ((Y ω)^2+(v:ℝ))]
  have hm := (((h.aemeasurable.pow_const (2:ℕ)).sub_const (v:ℝ)).pow_const (2:ℕ)).aestronglyMeasurable
  have hf := hi.mono' hm (ae_of_all _ hb)
  refine ⟨h₂.sub (integrable_const _), ?_,hf,?_⟩
  · rw [integral_sub h₂ (integrable_const _),gaussian_second_moment h,integral_const]
    simp
  · calc
      _ ≤ ∫ ω, 2*|Y ω|^4+2*(v:ℝ)^2 ∂P := integral_mono hf hi (fun ω =>
        (le_norm_self _).trans (hb ω))
      _ = _ := by
        rw [integral_add (h₄.const_mul 2) (integrable_const _),integral_const_mul,hm₄,integral_const]
        simp only [probReal_univ,one_smul]
        rw [show (sqrt (v:ℝ))^4 = (v:ℝ)^2 by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_sqrt v.coe_nonneg]]
        ring

end ParabolicKS
