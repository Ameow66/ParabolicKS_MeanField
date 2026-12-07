module

public import ParabolicKS.HeatLawTests
public import ParabolicKS.MainTheorem

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal

namespace ParabolicKS

attribute [local instance] pathMeas pathBorel

theorem cloudLaw_prob {d N} (hN : 0<N) (X : Fin N → Space d) : IsProbabilityMeasure (cloudLaw X) := by
  have H := cloudLaw_integral X (stronglyMeasurable_const (b := (1:ℝ)))
  apply isProbabilityMeasure_iff_real.mpr
  simpa [integral_const,smul_eq_mul,show (N:ℝ) ≠ 0 by exact_mod_cast hN.ne'] using H

theorem physical_cloud_aemeasurable {Ω d N T} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin N → Ω → Path d T} (hX : ∀ i, AEMeasurable (X i) P) (v : ℝ) (t : Time T) (x : Space d) :
    AEMeasurable (fun ω => smoothedCloud v (fun i => X i ω) t.val x) P := by
  have H (i : Fin N) : AEMeasurable (fun ω => X i ω t) P := (continuous_eval_const t).measurable.comp_aemeasurable (hX i)
  have hg : Measurable (fun z : Space d => heat d v (x-z)) := by unfold heat; fun_prop
  simpa only [smoothedCloud,atTime,dite_eq_left t.prop,Function.comp_def] using
    (Finset.aemeasurable_fun_sum Finset.univ (fun i _ => hg.comp_aemeasurable (H i))).const_mul (N:ℝ)⁻¹

theorem coarse_cloud_bound {d N T χ R h u A θ} (hN : 0<N) (hu : 0<u) (hh : 0<h) (hA : 0≤A)
    (hθ : 0<θ) (hs : sqrt h ≤ A) (c : Continuum d T χ R) (X : Fin N → Path d T)
    (t : Time T) (x : Space d) (hgood : A ≤ θ → densityError c h X t.val ≤ A/θ) :
    |smoothedCloud u X t.val x-smoothMeasure u (densityLaw (c.density t.val)) x| ≤
      (2*(heatSpatialSlope d u*commutatorConstant d)+(1+2*(4*π*u)^(-(d:ℝ)/2))/θ)*A := by
  let μ := cloudLaw (fun i => atTime (X i) t.val)
  let ν := densityLaw (c.density t.val)
  let : IsProbabilityMeasure μ := cloudLaw_prob hN _
  let : IsProbabilityMeasure ν := densityLaw_prob c t.prop
  let L := heatSpatialSlope d u*commutatorConstant d
  let M := (4*π*u)^(-(d:ℝ)/2)
  have hL : 0 ≤ L := mul_nonneg (heatSpatialSlope_nonneg d hu) (by unfold commutatorConstant; positivity)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  rw [← smoothMeasure_cloud]
  change |smoothMeasure u μ x-smoothMeasure u ν x| ≤ (2*L+(1+2*M)/θ)*A
  by_cases hg : A ≤ θ
  · have h₁ := smoothMeasure_lag μ hu hh x
    rw [abs_sub_comm] at h₁
    have h₂ := smoothMeasure_lag ν hu hh x
    have hD := (coarse_density_comparison c hN hu hh X t x).trans (hgood hg)
    rw [← smoothMeasure_cloud] at hD
    have H := (abs_sub_le (smoothMeasure u μ x) (smoothMeasure (u+h) μ x) (smoothMeasure u ν x)).trans
      (add_le_add h₁ ((abs_sub_le _ (smoothMeasure (u+h) ν x) _).trans (add_le_add hD h₂)))
    change _ ≤ L*sqrt h+(A/θ+L*sqrt h) at H
    have hpos : 0 ≤ (2*M/θ)*A := by positivity
    apply H.trans
    rw [show (2*L+(1+2*M)/θ)*A = L*A+(A/θ+L*A)+(2*M/θ)*A by ring]
    linarith [mul_le_mul_of_nonneg_left hs hL]
  · have hnorm (ρ : Measure (Space d)) [IsProbabilityMeasure ρ] : |smoothMeasure u ρ x| ≤ M := by
      have H := smoothMeasure_bounds ρ hu x
      simpa only [abs_of_nonneg H.1,probReal_univ,one_mul] using H.2
    have H := (abs_sub _ _).trans (add_le_add (hnorm μ) (hnorm ν))
    have hB := mul_le_mul_of_nonneg_left (le_of_not_ge hg) (show 0 ≤ (1+2*M)/θ by positivity)
    have he : (1+2*M)/θ*θ=1+2*M := div_mul_cancel₀ _ hθ.ne'
    nlinarith [mul_nonneg hL hA]

theorem coarse_cloud_moment {d : ℕ} {T χ R β u : ℝ} (hd : 2 ≤ d) (hT : 0 < T) (hχ : 0≤χ)
    (hR : 0≤R) (hβ : 0<β) (hcut : β<1/((d:ℝ)+1)) (hu : 0<u) :
    ∃ C : ℝ, 0<C ∧ ∀ {N Ω} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {c : Continuum d T χ R} {mode} (sys : Coupling (N := N) P c mode (cutoff N β))
      (_ : 2 ≤ N) (t : Time T) (x : Space d),
      (∫ ω,|smoothedCloud u (fun i => sys.particle i ω) t.val x-smoothMeasure u (densityLaw (c.density t.val)) x| ∂P)
        ≤ C*(N:ℝ)^(-rate d β) := by
  let Q := 1+4*sourceCoefficient d χ
  let J := (2:ℝ)^(((d:ℝ)+1)/2)
  have hQ : 1 ≤ Q := by dsimp [Q]; linarith [sourceCoefficient_nonneg hd hχ]
  obtain ⟨θ,_,hθ,_,H⟩ := good_field_and_density hd hT.le hχ hR
  let K := 2*(heatSpatialSlope d u*commutatorConstant d)+(1+2*(4*π*u)^(-(d:ℝ)/2))/θ
  have hK : 0≤K := by dsimp [K,commutatorConstant]; positivity [heatSpatialSlope_nonneg d hu]
  obtain ⟨M,hM,Hm⟩ := normalised_fluctuation_moment (J := J) (p := (2:ℝ)) hd hT (by norm_num) (by linarith : 0≤Q)
  refine ⟨1+K*M.toReal,by positivity,?_⟩
  intro N Ω _ P _ c mode sys hN t x
  let n : ℝ := N
  let r := rate d β
  let ε := cutoff N β
  let h := ε/2
  have hn : 0<n := by dsimp [n]; exact_mod_cast (show 0<N by omega)
  obtain ⟨hε,hε₁,hs,hbias,_⟩ := cutoff_scale_bounds hd hN hχ hβ hcut
  have hh : 0<h := half_pos hε
  have hh₁ : h≤1 := by dsimp only [h,ε]; linarith
  have he : 2*h=ε := by dsimp only [h]; ring
  have hprod : n^r*n^(-r)=1 := by rw [← rpow_add hn]; simp
  have hprod' : n^(-r)*n^r=1 := by rw [mul_comm,hprod]
  have hs' : n^r*fluctuationScale d N h ≤ J := by
    apply (mul_le_mul_of_nonneg_left hs (rpow_nonneg hn.le r)).trans_eq
    change n^r*(J*n^(-r))=J; rw [mul_left_comm,hprod,mul_one]
  let X ω i := sys.particle i ω
  let F ω := fluctuationSize c mode ε h (X ω) (fun i => sys.drivers.initial i ω)
  let Z ω := Q+n^r*(F ω).toReal
  let e (ω : Ω) := |smoothedCloud u (X ω) t.val x-smoothMeasure u (densityLaw (c.density t.val)) x|
  have hF : AEMeasurable F P := fluctuationSize_aemeasurable sys hd hN hT.le hχ hε h
  have hZ : AEMeasurable Z P := aemeasurable_const.add (aemeasurable_const.mul hF.ennreal_toReal)
  have hemeas : AEMeasurable e P := continuous_abs.measurable.comp_aemeasurable
    ((physical_cloud_aemeasurable sys.particle_meas u t x).sub_const _)
  have hZ₁ ω : 1 ≤ Z ω := hQ.trans (le_add_of_nonneg_right (by positivity))
  have hZM := Hm sys hN hχ hε hh hh₁ (rpow_nonneg hn.le r) hs'
  have HB : MomentBound 1 r (1+K*M.toReal^(1/(1:ℝ))) P N e := by
    apply momentBound_of_normalised (m := (2:ℝ)) (by omega) (by norm_num) (by norm_num) hK hemeas hZ
      (fun _ => abs_nonneg _) (fun ω => by linarith [hZ₁ ω]) hM (by simpa only [mul_one] using hZM)
    filter_upwards [initial_noise_bound sys hd hN hT.le hχ hε hh,fluctuation_finite sys hd hN hT hχ hε hh hh₁] with ω hi hfin
    let A := n^(-r)*Z ω
    have hAid : A=n^(-r)*Q+(F ω).toReal := by dsimp only [A,Z]; rw [mul_add,← mul_assoc,hprod',one_mul]
    have hb : sqrt (2*h)+diagonalBound d N χ (2*h) ≤ A := by
      rw [he,hAid]; change sqrt ε+diagonalBound d N χ ε ≤ Q*n^(-r) at hbias
      linarith [ENNReal.toReal_nonneg (a := F ω)]
    have hsA : sqrt h ≤ A := (sqrt_le_sqrt (by linarith : h≤2*h)).trans
      ((le_add_of_nonneg_right (diagonalBound_nonneg hd hN hχ (by positivity))).trans hb)
    have hfree (s : Time T) (z : Space d) :
        |smoothedCloud (h+s.val) (X ω) 0 z-evolve (h+s.val) (c.density 0) z|+|spatialNoise c mode (2*h) h (X ω) s z| ≤ A := by
      rw [he,hAid]
      have H' := ENNReal.toReal_mono hfin (hi s z)
      rw [ENNReal.toReal_ofReal (add_nonneg (abs_nonneg _) (abs_nonneg _))] at H'
      exact H'.trans (le_add_of_nonneg_left (mul_nonneg (rpow_nonneg hn.le _) (by linarith)))
    have hgood hg := (H hN hh c mode (X ω) hb hg hfree).1 t
    apply (coarse_cloud_bound (by omega) hu hh ((sqrt_nonneg _).trans hsA) hθ hsA c (X ω) t x hgood).trans
    change K*(n^(-r)*Z ω) ≤ K*n^(-r)*(Z ω)^(2:ℝ)
    rw [← mul_assoc,Real.rpow_two]
    exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (sub_nonneg.mpr (hZ₁ ω)) (show 0≤Z ω by linarith [hZ₁ ω])])
      (mul_nonneg hK (rpow_nonneg hn.le _))
  simpa only [Real.rpow_one,div_one] using HB.2

end ParabolicKS
