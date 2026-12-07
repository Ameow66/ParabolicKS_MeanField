module

public import ParabolicKS.DensityComparison

@[expose] public section
noncomputable section
open MeasureTheory Set Real

namespace ParabolicKS

/-- The threshold and the multiplier are chosen before the cutoff, the sample size,
the summation convention and the particle paths. -/
theorem good_field_and_density {d T χ R} (hd : 2 ≤ d) (hT : 0 ≤ T) (hχ : 0 ≤ χ) (hR : 0 ≤ R) :
    ∃ θ K : ℝ, 0 < θ ∧ 0 < K ∧ ∀ {N h A} (_ : 2 ≤ N) (_ : 0 < h)
      (c : Continuum d T χ R) (mode : Convention) (X : Fin N → Path d T),
      sqrt (2*h)+diagonalBound d N χ (2*h) ≤ A → A ≤ θ →
      (∀ (t : Time T) (x : Space d), |smoothedCloud (h+t.val) X 0 x-evolve (h+t.val) (c.density 0) x|+
        |spatialNoise c mode (2*h) h X t x| ≤ A) →
      (∀ s : Time T, densityError c h X s.val ≤ A/θ) ∧
      ∀ i (s : Time T), ‖driftAlong c mode (2*h) X i s.val-c.drift s.val (atTime (X i) s.val)‖ ≤ K*A := by
  let F := fluxCoefficient d χ R
  let G := gradientMassConstant d
  let L := forceCoefficient d χ R
  let C := 2+G*F
  obtain ⟨hL,hF⟩ := fluxCoefficients_nonneg (d := d) hχ hR
  change 0 ≤ F at hF
  change 0 ≤ L at hL
  have hG : 0 ≤ G := by dsimp [G,gradientMassConstant]; positivity
  have hC : 2 ≤ C := le_add_of_nonneg_right (mul_nonneg hG hF)
  have hC₀ : 0 ≤ C := by linarith
  obtain ⟨a,ha,hk,hsmall⟩ := exists_halfKernel_weight C
  let θ := 1/(4*exp (a*T))
  let K := 1+L*(9*C*exp (a*T))
  refine ⟨θ,K,by dsimp [θ]; positivity,by dsimp [K]; positivity,?_⟩
  intro N h A hN hh c mode X hcut hgood hfree
  let D := densityError c h X
  let B := fluxProxy A D
  have hn : 0<N := by omega
  have hA : 0 < A := lt_of_lt_of_le (add_pos_of_pos_of_nonneg (sqrt_pos.2 (by positivity))
    (diagonalBound_nonneg hd hN hχ (by positivity))) hcut
  have he : 4*A*exp (a*T) ≤ 1 := by
    change A ≤ 1/(4*exp (a*T)) at hgood
    have H := (le_div_iff₀ (by positivity : 0 < 4*exp (a*T))).mp hgood
    linarith
  have hc : ContinuousOn D (Icc 0 T) := continuousOn_iff_continuous_domRestrict.mpr (continuous_densityError c hn hh X)
  have hD := fun r (hr : r ∈ Icc 0 T) => (densityError_spec c hn hh X hr).2
  have hv r (hr : r ∈ Icc 0 T) : 0 ≤ volterraHalf D r := (volterraHalf_bounds hT hc hD hr).1
  have hW r (hr : r ∈ Icc 0 T) : 0 ≤ A+D r+volterraHalf D r := add_nonneg (add_nonneg hA.le (hD r hr).1) (hv r hr)
  have hB r (hr : r ∈ Icc 0 T) : 0 ≤ B r := mul_nonneg (by linarith [(hD r hr).1] : 0 ≤ 1+D r) (hW r hr)
  have hJ r (hr : r ∈ Icc 0 T) := fluxProxy_intervalIntegrable hT hA.le hc hD hr
  have H := stopped_volterra_control (T := T) (D := D) (B := B) hC₀ ha hk hsmall hA he hc
    (fun s hs => intervalIntegrable_densityError_kernel c hn hh X le_rfl hs.1 hs.2 s) hJ
    (fun r hr hm => mul_le_mul_of_nonneg_right (by linarith : 1+D r ≤ C) (hW r hr))
    (by
      intro r hr
      have hVB : 0 ≤ volterraHalf B r := intervalIntegral.integral_nonneg hr.1 (fun s hs =>
        mul_nonneg (rpow_nonneg (sub_nonneg.mpr hs.2) _) (hB s ⟨hs.1,hs.2.trans hr.2⟩))
      apply (density_comparison hd hN hχ hh c mode X hcut hfree ⟨r,hr⟩).trans
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (show G*F ≤ C by dsimp only [C]; linarith) hVB))
  constructor
  · intro s
    have Hs := (H.1 s.val s.prop).le.trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left s.prop.2 ha.le)) (by positivity : 0 ≤ 4*A))
    exact Hs.trans_eq (by dsimp only [θ]; field_simp)
  intro i s
  have hi := proxy_force_bound hd hN hχ hh c mode X hcut s
  have hWB : A+D s.val+volterraHalf D s.val ≤ B s.val :=
    le_mul_of_one_le_left (hW _ s.prop) (by linarith [(hD _ s.prop).1])
  have hET := exp_le_exp.mpr (mul_le_mul_of_nonneg_left s.prop.2 ha.le)
  have hB' := (H.2 _ s.prop).trans (mul_le_mul_of_nonneg_left hET (by positivity))
  apply ((hi.2 i).trans (hi.1.trans (mul_le_mul_of_nonneg_left (hWB.trans hB') hL))).trans
  change L*(9*C*A*exp (a*T)) ≤ (1+L*(9*C*exp (a*T)))*A
  nlinarith

theorem good_field_stability {d T χ R} (hd : 2 ≤ d) (hT : 0 ≤ T) (hχ : 0 ≤ χ) (hR : 0 ≤ R) :
    ∃ θ K : ℝ, 0 < θ ∧ 0 < K ∧ ∀ {N h A} (_ : 2 ≤ N) (_ : 0 < h)
      (c : Continuum d T χ R) (mode : Convention) (X : Fin N → Path d T),
      sqrt (2*h)+diagonalBound d N χ (2*h) ≤ A → A ≤ θ →
      (∀ (t : Time T) (x : Space d), |smoothedCloud (h+t.val) X 0 x-evolve (h+t.val) (c.density 0) x|+
        |spatialNoise c mode (2*h) h X t x| ≤ A) →
      ∀ i (s : Time T), ‖driftAlong c mode (2*h) X i s.val-c.drift s.val (atTime (X i) s.val)‖ ≤ K*A := by
  obtain ⟨θ,K,hθ,hK,H⟩ := good_field_and_density hd hT hχ hR
  exact ⟨θ,K,hθ,hK,fun hn hh c mode X hc hA hf => (H hn hh c mode X hc hA hf).2⟩

end ParabolicKS
