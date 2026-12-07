module

public import ParabolicKS.CoarseCloud
public import ParabolicKS.IndependentCopies
public import ParabolicKS.PathChaos

@[expose] public section
noncomputable section
open Real MeasureTheory ProbabilityTheory Set Filter Function
open scoped Topology NNReal

namespace ParabolicKS

attribute [local instance] pathMeas pathBorel

theorem heat_cloud_path_error {d N T u} (hN : 0<N) (hu : 0<u) (X Y : Fin N → Path d T)
    (t : Time T) (x : Space d) :
    |smoothedCloud u X t.val x-smoothedCloud u Y t.val x| ≤ heatSpatialSlope d u*trajectoryError X Y := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  let e := trajectoryError X Y
  let L := heatSpatialSlope d u
  have hL : 0 ≤ L := heatSpatialSlope_nonneg d hu
  have hpt i : |heat d u (x-X i t)-heat d u (x-Y i t)| ≤ L*e := by
    have H := heat_lipschitz_uniform hu le_rfl (x-X i t) (x-Y i t)
    rw [show (x-X i t)-(x-Y i t)=Y i t-X i t by abel,norm_sub_rev] at H
    exact H.trans (mul_le_mul_of_nonneg_left ((trajectoryError_le_iff (trajectoryError_nonneg _ _)).mp le_rfl i t) hL)
  simp only [smoothedCloud,atTime,dite_eq_left t.prop,← mul_sub,← Finset.sum_sub_distrib,
    abs_mul,abs_of_nonneg (show 0 ≤ (N:ℝ)⁻¹ by positivity)]
  apply (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ Finset.univ).trans (Finset.sum_le_sum (fun i _ => hpt i)))
    (show 0 ≤ (N:ℝ)⁻¹ by positivity)).trans_eq
  simp [hn,L,e]

theorem reference_heat_expectation {d N T Ω} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Fin N → Ω → Path d T} {ν : Measure (Path d T)} (hY : ∀ i, HasLaw (Y i) ν P)
    (hN : 0<N) {u : ℝ} (hu : 0<u) (t : Time T) (x : Space d) :
    (∫ ω,smoothedCloud u (fun i => Y i ω) t.val x ∂P) = smoothMeasure u (ν.map (fun Z => Z t)) x := by
  let g (z : Space d) := heat d u (x-z)
  have hg : Measurable g := by unfold g heat; fun_prop
  let J := smoothMeasure u (ν.map (fun Z => Z t)) x
  have hm : Measurable (fun Z : Path d T => Z t) := (continuous_eval_const t).measurable
  have hI i : Integrable (fun ω => g (Y i ω t)) P := (integrable_const ((4*π*u)^(-(d:ℝ)/2))).mono'
    (hg.comp_aemeasurable (hm.comp_aemeasurable (hY i).aemeasurable)).aestronglyMeasurable
    (ae_of_all _ (fun ω => by
      change |heat d u (x-Y i ω t)| ≤ _
      rw [abs_of_pos (heat_pos d hu _)]; exact heat_sup_bound hu _))
  have he (i : Fin N) : (∫ ω,g (Y i ω t) ∂P) = J :=
    ((hasLaw_map (P := ν) hm.aemeasurable).comp (hY i)).integral_comp hg.aestronglyMeasurable
  simp only [smoothedCloud,atTime,dite_eq_left t.prop,integral_const_mul]
  change (N:ℝ)⁻¹*(∫ ω,∑ i,g (Y i ω t) ∂P)=J
  rw [integral_finsetSum Finset.univ (fun i _ => hI i)]
  simp [he,show (N:ℝ) ≠ 0 by exact_mod_cast hN.ne']

theorem heat_law_comparison {d N T χ R β Ω} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c : Continuum d T χ R} {mode} (sys : Coupling (N := N) P c mode (cutoff N β))
    {ν : Measure (Path d T)} (hY : ∀ i, HasLaw (sys.reference i) ν P) (hN : 0<N) {u : ℝ} (hu : 0<u)
    {C J : ℝ} (t : Time T) (x : Space d)
    (hM : MomentBound 1 (rate d β) C P N (fun ω => trajectoryError (fun i => sys.particle i ω) (fun i => sys.reference i ω)))
    (hD : (∫ ω,|smoothedCloud u (fun i => sys.particle i ω) t.val x-smoothMeasure u (densityLaw (c.density t.val)) x| ∂P)
      ≤ J*(N:ℝ)^(-rate d β)) :
    |smoothMeasure u (ν.map (fun Z => Z t)) x-smoothMeasure u (densityLaw (c.density t.val)) x| ≤
      (heatSpatialSlope d u*C+J)*(N:ℝ)^(-rate d β) := by
  let X ω i := sys.particle i ω
  let Y ω i := sys.reference i ω
  let e ω := trajectoryError (X ω) (Y ω)
  let ρ := smoothMeasure u (densityLaw (c.density t.val)) x
  let K := heatSpatialSlope d u
  let D ω := |smoothedCloud u (X ω) t.val x-ρ|
  have hI : Integrable e P := by simpa only [Real.rpow_one] using hM.1
  have hM' : (∫ ω,e ω ∂P) ≤ C*(N:ℝ)^(-rate d β) := by simpa only [Real.rpow_one,div_one] using hM.2
  have hc {Z : Fin N → Ω → Path d T} (hZ : ∀ i, AEMeasurable (Z i) P) :
      Integrable (fun ω => smoothedCloud u (fun i => Z i ω) t.val x) P := by
    apply (integrable_const ((4*π*u)^(-(d:ℝ)/2))).mono' (physical_cloud_aemeasurable hZ u t x).aestronglyMeasurable
    apply ae_of_all; intro ω
    obtain ⟨hl,hh⟩ := cloud_bounds hN hu (fun i => Z i ω) t.val x
    simpa only [Real.norm_eq_abs,abs_of_nonneg hl] using hh
  have hDint : Integrable D P := ((hc sys.particle_meas).sub (integrable_const ρ)).abs
  have hpt (ω : Ω) : |smoothedCloud u (Y ω) t.val x-ρ| ≤ K*e ω+D ω := by
    apply (abs_sub_le _ (smoothedCloud u (X ω) t.val x) _).trans
    rw [abs_sub_comm (smoothedCloud u (Y ω) t.val x)]
    exact add_le_add (heat_cloud_path_error hN hu (X ω) (Y ω) t x) le_rfl
  have H := norm_integral_le_of_norm_le (f := fun ω => smoothedCloud u (Y ω) t.val x-ρ)
    ((hI.const_mul K).add hDint) (ae_of_all _ hpt)
  rw [integral_sub (hc sys.reference_meas) (integrable_const ρ),integral_const,probReal_univ,one_smul] at H
  change |(∫ ω,smoothedCloud u (Y ω) t.val x ∂P)-ρ| ≤ ∫ ω,K*e ω+D ω ∂P at H
  rw [integral_add (hI.const_mul K) hDint,integral_const_mul] at H
  rw [← reference_heat_expectation hY hN hu t x]
  exact H.trans ((add_le_add (mul_le_mul_of_nonneg_left hM' (heatSpatialSlope_nonneg d hu)) hD).trans_eq (by ring))

/-- Identify the reference marginal by testing against every macroscopic heat bump.
The same reference path law is realised on arbitrarily large finite product spaces. -/
theorem reference_marginal_from_copies {d T χ R Ω} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hb : IsBrownianReal B P) (hd : 2 ≤ d) (hT : 0<T) (hχ : 0<χ)
    (c : Continuum d T χ R) {ν : Measure (Path d T)} [IsProbabilityMeasure ν]
    (hY : ∀ {N : ℕ} {mode ε} (sys : Coupling (N := N) (copyMeasure d N (densityLaw (c.density 0)) P) c mode ε),
      ∀ i, HasLaw (sys.reference i) ν (copyMeasure d N (densityLaw (c.density 0)) P)) (t : Time T) :
    ν.map (fun Z => Z t) = densityLaw (c.density t.val) := by
  have hzero : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  let : IsProbabilityMeasure (densityLaw (c.density 0)) := densityLaw_prob c hzero
  let : IsProbabilityMeasure (densityLaw (c.density t.val)) := densityLaw_prob c t.prop
  let hm : Measurable (fun Z : Path d T => Z t) := (continuous_eval_const t).measurable
  let : IsProbabilityMeasure (ν.map (fun Z => Z t)) := (hasLaw_map (P := ν) hm.aemeasurable).isProbabilityMeasure_iff.mp inferInstance
  let β := 1/((d:ℝ)+2)
  have hβ : 0<β := by dsimp [β]; positivity
  have hcut : β<1/((d:ℝ)+1) := one_div_lt_one_div_of_lt (by positivity) (by linarith)
  obtain ⟨C,_,H⟩ := uniform_trajectory_moments d hd T χ R β hT hχ hβ hcut 1 le_rfl
  apply smoothMeasure_determines_law
  intro u hu x
  obtain ⟨J,_,HJ⟩ := coarse_cloud_moment hd hT hχ.le (densityLaw_bounds c hzero).1 hβ hcut hu
  let a := smoothMeasure u (ν.map (fun Z => Z t)) x-smoothMeasure u (densityLaw (c.density t.val)) x
  have hbd : ∀ᶠ n : ℕ in atTop, |a| ≤ (heatSpatialSlope d u*C+J)*(n:ℝ)^(-rate d β) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    obtain ⟨D⟩ := copy_drivers (N := n) (ρ₀ := c.density 0) hb
    have hε : 0<cutoff n β := rpow_pos_of_pos (by exact_mod_cast (show 0<n by omega)) _
    obtain ⟨sys,_⟩ := exists_coupling c D .inclusive hd hn hT.le hχ.le hε
    exact heat_law_comparison sys (hY sys) (by omega) hu t x
      (H n hn .inclusive c _ _ sys) (HJ sys hn t x)
  have hlim := ((tendsto_rpow_neg_atTop (cutoff_rate_pos hβ hcut)).comp tendsto_natCast_atTop_atTop).const_mul
    (heatSpatialSlope d u*C+J)
  have hz : |a| ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa using hlim) hbd
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hz (abs_nonneg _)))

theorem reference_marginal {d N T χ R ε Ω} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c : Continuum d T χ R} {mode} (sys : Coupling (N := N) P c mode ε) (hd : 2 ≤ d)
    (hT : 0<T) (hχ : 0<χ) (i : Fin N) (t : Time T) :
    HasLaw (fun ω => sys.reference i ω t) (densityLaw (c.density t.val)) P := by
  obtain ⟨ν,hν,H⟩ := reference_iid_law hT.le c
  let : IsProbabilityMeasure ν := hν
  have hm : Measurable (fun Z : Path d T => Z t) := (continuous_eval_const t).measurable
  have hzero := densityLaw_prob c (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT.le⟩)
  let : IsProbabilityMeasure (densityLaw (c.density 0)) := hzero
  have hl := reference_marginal_from_copies (sys.drivers.brownian i ⟨0,by omega⟩) hd hT hχ c (ν := ν)
    (fun s => (H s).2) t
  rw [← hl]
  exact (hasLaw_map (P := ν) hm.aemeasurable).comp ((H sys).2 i)

end ParabolicKS
