module

public import ParabolicKS.FluxStability

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter

namespace ParabolicKS

def fluxProxy (A : ℝ) (D : ℝ → ℝ) (s : ℝ) :=
  (1+D s)*(A+D s+volterraHalf D s)

theorem volterraHalf_bounds {T M : ℝ} {D : ℝ → ℝ} (hT : 0 ≤ T)
    (hc : ContinuousOn D (Icc 0 T)) (hD : ∀ s ∈ Icc 0 T, D s ∈ Icc 0 M)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 ≤ volterraHalf D t ∧ volterraHalf D t ≤ 2*sqrt T*M := by
  have hi := (halfKernel_intervalIntegrable t 0 t).mul_continuousOn
    (hc.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2))
  have hM := (hD 0 ⟨le_rfl,hT⟩).1.trans (hD 0 ⟨le_rfl,hT⟩).2
  constructor
  · apply intervalIntegral.integral_nonneg ht.1
    intro r hr
    exact mul_nonneg (rpow_nonneg (sub_nonneg.mpr hr.2) _) (hD r ⟨hr.1,hr.2.trans ht.2⟩).1
  · unfold volterraHalf
    calc
      _ ≤ ∫ r in (0:ℝ)..t, halfKernel (t-r)*M := by
        apply intervalIntegral.integral_mono_on ht.1 hi ((halfKernel_intervalIntegrable t 0 t).mul_const M)
        intro r hr
        exact mul_le_mul_of_nonneg_left (hD r ⟨hr.1,hr.2.trans ht.2⟩).2 (rpow_nonneg (sub_nonneg.mpr hr.2) _)
      _ ≤ _ := by
        rw [intervalIntegral.integral_mul_const,halfKernel_mass ht.1,sub_zero]
        exact mul_le_mul_of_nonneg_right (by linarith [sqrt_le_sqrt ht.2]) hM

theorem fluxProxy_intervalIntegrable {T M A : ℝ} {D : ℝ → ℝ} (hT : 0 ≤ T) (hA : 0 ≤ A)
    (hc : ContinuousOn D (Icc 0 T)) (hD : ∀ s ∈ Icc 0 T, D s ∈ Icc 0 M)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun r => halfKernel (t-r)*fluxProxy A D r) volume 0 t := by
  let e (r : ℝ) := D (Set.projIcc 0 T hT r).val
  have he : Continuous e := (continuousOn_iff_continuous_domRestrict.mp hc).comp continuous_projIcc
  have hEq {r : ℝ} (hr : r ∈ Icc 0 T) : e r = D r := congrArg D (congrArg Subtype.val (projIcc_of_mem hT hr))
  let V (s : ℝ) := ∫ r in (0:ℝ)..max s 0, halfKernel (s-r)*e r
  have hm : Measurable V := measurable_primitive_family (f := fun q : ℝ × ℝ => halfKernel (q.1-q.2)*e q.2)
    (by unfold halfKernel; fun_prop) (measurable_id.max measurable_const) (fun _ => le_max_right _ _)
  have hV {s : ℝ} (hs : s ∈ Icc 0 T) : V s = volterraHalf D s := by
    dsimp [V,volterraHalf]; rw [max_eq_left hs.1]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs.1]
    intro r hr
    exact congrArg (halfKernel (s-r)*·) (hEq ⟨hr.1,hr.2.trans hs.2⟩)
  let B (r : ℝ) := (1+e r)*(A+e r+V r)
  have hmB : Measurable B := (measurable_const.add he.measurable).mul ((measurable_const.add he.measurable).add hm)
  have hB {r : ℝ} (hr : r ∈ Icc 0 T) : B r = fluxProxy A D r := by simp only [B,fluxProxy,hEq hr,hV hr]
  let C := (1+M)*(A+M+2*sqrt T*M)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
  have hae : ∀ᵐ r ∂(volume.restrict (Ioc 0 t)), r ∈ Ioc 0 t := ae_restrict_mem measurableSet_Ioc
  have H := (((halfKernel_intervalIntegrable t 0 t).mul_const C).1)
  have hmK : Measurable (fun r => halfKernel (t-r)*B r) := (by unfold halfKernel; fun_prop : Measurable (fun r => halfKernel (t-r))).mul hmB
  apply H.mono' (hmK.aestronglyMeasurable.congr _) _
  · filter_upwards [hae] with r hr
    rw [hB ⟨hr.1.le,hr.2.trans ht.2⟩]
  · filter_upwards [hae] with r hr
    have hrT : r ∈ Icc 0 T := ⟨hr.1.le,hr.2.trans ht.2⟩
    obtain ⟨hd₀,hd₁⟩ := hD r hrT
    obtain ⟨hv₀,hv₁⟩ := volterraHalf_bounds hT hc hD hrT
    have hk : 0 ≤ halfKernel (t-r) := rpow_nonneg (sub_nonneg.mpr hr.2) _
    have hpos : 0 ≤ fluxProxy A D r := mul_nonneg (by linarith) (by linarith)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hk hpos)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith : 1+D r ≤ 1+M)
      (by linarith : A+D r+volterraHalf D r ≤ A+M+2*sqrt T*M) (by linarith) (by linarith)) hk

def forceCoefficient (d : ℕ) (χ R : ℝ) :=
  1+2*χ*gradientMassConstant d*(1+R)

def fluxCoefficient (d : ℕ) (χ R : ℝ) :=
  (1+R)*forceCoefficient d χ R+R+R*commutatorConstant d*(1+2*R)

theorem fluxCoefficients_nonneg {d : ℕ} {χ R : ℝ} (hχ : 0 ≤ χ) (hR : 0 ≤ R) :
    0 ≤ forceCoefficient d χ R ∧ 0 ≤ fluxCoefficient d χ R := by
  unfold forceCoefficient fluxCoefficient
  dsimp [forceCoefficient,gradientMassConstant,commutatorConstant]; constructor <;> positivity

theorem proxy_force_bound {d N T χ R h A} (hd : 2 ≤ d) (hN : 2 ≤ N) (hχ : 0 ≤ χ) (hh : 0 < h)
    (c : Continuum d T χ R) (mode : Convention) (X : Fin N → Path d T)
    (hcut : sqrt (2*h)+diagonalBound d N χ (2*h) ≤ A) (s : Time T) :
    let D := densityError c h X
    let V := diagonalBound d N χ (2*h) + 2*χ*gradientMassConstant d*(R*sqrt (2*h)+volterraHalf D s.val)
    V ≤ forceCoefficient d χ R*(A+D s.val+volterraHalf D s.val) ∧
      ∀ i, ‖driftAlong c mode (2*h) X i s.val-c.drift s.val (atTime (X i) s.val)‖ ≤ V := by
  let D := densityError c h X
  have hR := (densityLaw_bounds c s.prop).1
  have hdiag := diagonalBound_nonneg hd hN hχ (by positivity : 0 < 2*h)
  have hden := fun r (hr : r ∈ Icc 0 T) => (densityError_spec c (by omega : 0<N) hh X hr).2
  have hc : ContinuousOn D (Icc 0 T) := continuousOn_iff_continuous_domRestrict.mpr
    (continuous_densityError c (by omega : 0<N) hh X)
  have hv := (volterraHalf_bounds (s.prop.1.trans s.prop.2) hc hden s.prop).1
  have hD := (hden _ s.prop).1
  have hG : 0 ≤ 2*χ*gradientMassConstant d := by dsimp [gradientMassConstant]; positivity
  let W := A+D s.val+volterraHalf D s.val
  change 0 ≤ D s.val at hD
  change 0 ≤ volterraHalf D s.val at hv
  have hδ : diagonalBound d N χ (2*h) ≤ W := by dsimp [W]; linarith [sqrt_nonneg (2*h)]
  have he : sqrt (2*h) ≤ W := by dsimp [W]; linarith
  have hk : volterraHalf D s.val ≤ W := by dsimp [W]; linarith [sqrt_nonneg (2*h)]
  constructor
  · change _ ≤ (1+2*χ*gradientMassConstant d*(1+R))*W
    have hu := add_le_add (mul_le_mul_of_nonneg_left he hR) hk
    have hx := add_le_add hδ (mul_le_mul_of_nonneg_left hu hG)
    exact hx.trans_eq (by ring)
  · intro i
    exact (norm_sub_le_norm_sub_add_norm_sub _ (commonDrift c (2*h) X s.val (atTime (X i) s.val)) _).trans
      (add_le_add (individual_commonDrift hd hN hχ (by positivity) c mode X i s.val _)
        (commonDrift_stability c (by omega) hχ hh X s _))

theorem proxy_flux_bound {d N T χ R h A} (hd : 2 ≤ d) (hN : 2 ≤ N) (hχ : 0 ≤ χ) (hh : 0 < h)
    (c : Continuum d T χ R) (mode : Convention) (X : Fin N → Path d T)
    (hcut : sqrt (2*h)+diagonalBound d N χ (2*h) ≤ A) (s : Time T) (x : Space d) :
    ‖cloudFlux c mode (2*h) h X s.val x-smoothFlux h (densityLaw (c.density s.val)) (c.drift s.val) x‖ ≤
      fluxCoefficient d χ R*fluxProxy A (densityError c h X) s.val := by
  let D := densityError c h X
  let U := D s.val
  let V := diagonalBound d N χ (2*h)+2*χ*gradientMassConstant d*(R*sqrt (2*h)+volterraHalf D s.val)
  let W := A+U+volterraHalf D s.val
  let L := forceCoefficient d χ R
  let J := commutatorConstant d
  have hR := (densityLaw_bounds c s.prop).1
  have hJ : 0 ≤ J := by dsimp [J,commutatorConstant]; positivity
  have hL : 0 ≤ L := (fluxCoefficients_nonneg (d := d) hχ hR).1
  have hdiag := diagonalBound_nonneg hd hN hχ (by positivity : 0 < 2*h)
  have hden := fun r (hr : r ∈ Icc 0 T) => (densityError_spec c (by omega : 0<N) hh X hr).2
  have hc : ContinuousOn D (Icc 0 T) := continuousOn_iff_continuous_domRestrict.mpr
    (continuous_densityError c (by omega : 0<N) hh X)
  have hv := (volterraHalf_bounds (s.prop.1.trans s.prop.2) hc hden s.prop).1
  change 0 ≤ volterraHalf D s.val at hv
  have hU : 0 ≤ U := (hden _ s.prop).1
  have hUW : U ≤ W := by dsimp only [W]; linarith [sqrt_nonneg (2*h)]
  have he : sqrt h ≤ W := by dsimp only [W]; linarith [sqrt_le_sqrt (show h ≤ 2*h by linarith)]
  have hW := hU.trans hUW
  have hV : V ≤ L*W := (proxy_force_bound hd hN hχ hh c mode X hcut s).1
  have h₁ : (R+U)*V ≤ ((1+R)*(1+U))*(L*W) := by
    exact ((mul_le_mul_of_nonneg_left hV (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hR hU]) (mul_nonneg hL hW)))
  have h₂ : R*U ≤ R*((1+U)*W) := mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hU hW]) hR
  have h₃ : R*J*sqrt h*((R+U)+R) ≤ R*J*W*((1+2*R)*(1+U)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left he (mul_nonneg hR hJ))
      (by nlinarith [mul_nonneg hR hU]) (by linarith) (by positivity)
  apply (field_flux_bound hd hN hχ hh c mode X s x).trans
  apply (add_le_add h₁ (add_le_add h₂ h₃)).trans_eq
  change _ = ((1+R)*L+R+R*J*(1+2*R))*((1+U)*W)
  ring

end ParabolicKS
