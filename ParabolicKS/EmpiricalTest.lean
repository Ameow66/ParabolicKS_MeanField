module

public import ParabolicKS.TimeChaos
public import Mathlib.Probability.Moments.Variance

@[expose] public section
noncomputable section
open Real MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace ParabolicKS

attribute [local instance] pathMeas pathBorel

/-- The unit constant in the sampling error follows from independence and
the variance bound for tests with absolute value at most one. -/
theorem sampling_abs_mean {N Ω} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hN : 0<N) (Y : Fin N → Ω → ℝ) (hind : iIndepFun Y P)
    (hm : ∀ i,AEMeasurable (Y i) P) (hb : ∀ i ω, |Y i ω|≤1) :
    (∫ ω,|(N:ℝ)⁻¹*(∑ i,Y i ω)-(N:ℝ)⁻¹*∑ i,(∫ v,Y i v ∂P)| ∂P) ≤ (sqrt (N:ℝ))⁻¹ := by
  have hLp i : MemLp (Y i) 2 P := MemLp.of_bound (hm i).aestronglyMeasurable 1 (ae_of_all _ (hb i))
  let S := ∑ i,Y i
  have hS : MemLp S 2 P := memLp_finsetSum' _ (fun i _ => hLp i)
  let W (ω : Ω) := S ω-(∫ v,S v ∂P)
  have hW : MemLp W 2 P := hS.sub (memLp_const _)
  have hV : variance S P ≤ N := by
    rw [show variance S P=∑ i,variance (Y i) P from IndepFun.variance_sum
      (fun i _ => hLp i) (fun _ _ _ _ hij => hind.indepFun hij)]
    apply (Finset.sum_le_sum (g := fun _ => (1:ℝ)) (fun i _ => ?_)).trans_eq (by simp)
    have H := variance_le_sq_of_bounded (X := Y i) (a := -1) (b := 1)
      (ae_of_all _ (fun ω => abs_le.mp (hb i ω))) (hm i)
    norm_num at H; exact H
  have hsq : (∫ ω,|W ω| ∂P)^2 ≤ N := by
    have H := variance_nonneg (fun ω => |W ω|) P
    have hW' : MemLp (fun ω => |W ω|) 2 P := hW.norm
    rw [variance_eq_sub hW'] at H
    have he : (∫ ω,((fun v => |W v|)^2) ω ∂P)=∫ ω,(W ω)^2 ∂P := by simp [Pi.pow_apply]
    change 0 ≤ (∫ ω,((fun v => |W v|)^2) ω ∂P) - (∫ ω,|W ω| ∂P)^2 at H
    rw [he] at H
    rw [variance_eq_integral hS.aemeasurable] at hV
    linarith
  have hsqrt : (∫ ω,|W ω| ∂P) ≤ sqrt N := by nlinarith [sq_sqrt (Nat.cast_nonneg N),sqrt_nonneg (N:ℝ)]
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hsum : (∫ v,S v ∂P)=∑ i,(∫ v,Y i v ∂P) := by
    change (∫ v,(∑ i,Y i) v ∂P)=_
    simp only [Finset.sum_apply]
    exact integral_finsetSum _ (fun i _ => (hLp i).integrable (by norm_num))
  have he (ω : Ω) : |(N:ℝ)⁻¹*(∑ i,Y i ω)-(N:ℝ)⁻¹*∑ i,(∫ v,Y i v ∂P)|=(N:ℝ)⁻¹*|W ω| := by
    rw [← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hn),← hsum]
    simp [W,S,Finset.sum_apply]
  simp_rw [he,integral_const_mul]
  apply (mul_le_mul_of_nonneg_left hsqrt (inv_nonneg.mpr hn.le)).trans_eq
  field_simp
  nlinarith [sq_sqrt hn.le]

/-- Section 5, expected absolute empirical error at each time. The bound is
uniform over times, both conventions, the number of particles, and all unit tests. -/
theorem empirical_test_bound {d : ℕ} {T χ R β : ℝ} (hd : 2≤d) (hT : 0<T) (hχ : 0<χ)
    (hβ : 0<β) (hcut : β<1/((d:ℝ)+1)) :
    ∃ C : ℝ, 0<C ∧ ∀ {N Ω} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {mode}
      {c : Continuum d T χ R} (sys : Coupling (N := N) P c mode (cutoff N β)) (_ : 2≤N)
      (t : Time T) (f : Space d → ℝ), LipschitzWith 1 f → (∀ z,|f z|≤1) →
      (∫ ω, |(N:ℝ)⁻¹*(∑ i,f (sys.particle i ω t))-(∫ z,f z ∂densityLaw (c.density t.val))| ∂P)
        ≤ C*(N:ℝ)^(-rate d β)+(sqrt (N:ℝ))⁻¹ := by
  obtain ⟨C,hC,H⟩ := uniform_trajectory_moments d hd T χ R β hT hχ hβ hcut 1 le_rfl
  refine ⟨C,hC,?_⟩
  intro N Ω _ P _ mode c sys hN t f hf hb
  let Y i (ω : Ω) := f (sys.reference i ω t)
  let E ω := trajectoryError (fun i => sys.particle i ω) (fun i => sys.reference i ω)
  let m := ∫ z,f z ∂densityLaw (c.density t.val)
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  obtain ⟨_,_,hY⟩ := reference_iid_law hT.le c
  have hi := (hY sys).1.comp (fun _ (z : Path d T) => f (z t)) (fun _ => (hf.continuous.comp (continuous_eval_const t)).measurable)
  have hm i : AEMeasurable (Y i) P := (hf.continuous.comp (continuous_eval_const t)).measurable.comp_aemeasurable (sys.reference_meas i)
  have hmean i : (∫ ω,Y i ω ∂P)=m := (reference_marginal sys hd hT hχ i t).integral_comp hf.continuous.aestronglyMeasurable
  have hs := sampling_abs_mean (by omega : 0<N) Y hi hm (fun i ω => hb _)
  simp only [hmean,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,inv_mul_cancel_left₀ hn.ne'] at hs
  obtain ⟨hI,hM⟩ := H N hN mode c Ω P sys
  change Integrable (fun ω => E ω^(1:ℝ)) P at hI
  change (∫ ω,E ω^(1:ℝ) ∂P)^(1/(1:ℝ)) ≤ _ at hM
  simp only [Real.rpow_one,div_one] at hI hM
  let S (ω : Ω) := (N:ℝ)⁻¹*(∑ i,Y i ω)-m
  have hS : Integrable S P := ((integrable_finsetSum Finset.univ (fun i _ =>
    (integrable_const (1:ℝ)).mono' (hm i).aestronglyMeasurable (ae_of_all _ (fun ω => hb _)))).const_mul _).sub (integrable_const _)
  have hbound ω : |(N:ℝ)⁻¹*(∑ i,f (sys.particle i ω t))-m| ≤ E ω+|S ω| := by
    have he (i : Fin N) : |f (sys.particle i ω t)-Y i ω| ≤ E ω :=
      (show |f (sys.particle i ω t)-Y i ω| ≤ dist (sys.particle i ω t) (sys.reference i ω t) by
        simpa [Y,Real.dist_eq] using hf.dist_le_mul (sys.particle i ω t) (sys.reference i ω t)).trans
      ((ContinuousMap.dist_apply_le_dist _).trans (dist_le_pi_dist (fun j => sys.particle j ω) (fun j => sys.reference j ω) i))
    have hsum := (Finset.abs_sum_le_sum_abs (fun i => f (sys.particle i ω t)-Y i ω) Finset.univ).trans
      (Finset.sum_le_sum (fun i _ => he i))
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.sum_sub_distrib] at hsum
    have h := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn.le)
    rw [inv_mul_cancel_left₀ hn.ne',← abs_of_pos (inv_pos.mpr hn),← abs_mul,mul_sub] at h
    exact (abs_sub_le _ ((N:ℝ)⁻¹*∑ i,Y i ω) m).trans (add_le_add h (le_refl |S ω|))
  have hleft : Integrable (fun ω => |(N:ℝ)⁻¹*(∑ i,f (sys.particle i ω t))-m|) P := by
    apply (hI.add hS.abs).mono' _ (ae_of_all _ (fun ω => by simpa only [Real.norm_eq_abs,abs_abs,Pi.add_apply] using hbound ω))
    apply AEMeasurable.aestronglyMeasurable
    apply continuous_abs.measurable.comp_aemeasurable
    exact (aemeasurable_const.mul (Finset.aemeasurable_fun_sum Finset.univ (fun i _ =>
      (hf.continuous.comp (continuous_eval_const t)).measurable.comp_aemeasurable (sys.particle_meas i)))).sub aemeasurable_const
  apply (integral_mono hleft (hI.add hS.abs) hbound).trans
  simp only [Pi.add_apply,integral_add hI hS.abs]
  exact add_le_add hM hs

end ParabolicKS
