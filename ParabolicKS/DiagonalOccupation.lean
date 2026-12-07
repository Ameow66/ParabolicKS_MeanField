module

public import ParabolicKS.AnnularOccupation
public import ParabolicKS.DiagonalKernel

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped ENNReal Topology

namespace ParabolicKS

/-- Finiteness of the diagonal integral would force the fraction of lags in
every fixed Brownian annulus to vanish on shrinking windows. -/
theorem finite_diagonal_forces_outside {d T t decay η} (X Z : Path d T)
    (hd : 2≤d) (ht : t∈Ioc 0 T) (hdecay : 0≤decay) (hη : 0<η)
    (hpert : ∀ δ : ℝ, 0<δ → ∃ b : ℝ, 0<b ∧ ∀ u ∈ Ioc 0 (min b t),
      ‖normalizedLag X t u-normalizedLag Z t u‖ ≤ δ)
    (hfin : (∫⁻ u in Ioc 0 η, ENNReal.ofReal
      (diagonalKernel decay u (atTime X t-atTime X (t-u)))) ≠ ⊤) (m : ℕ) :
    Tendsto (fun n => outsideFraction m n Z t) atTop (𝓝 1) := by
  let s := lagScale t
  let U (n : ℕ) := Ioc (s n) (2*s n)
  let f (u : ℝ) := ENNReal.ofReal (diagonalKernel decay u (atTime X t-atTime X (t-u)))
  let M := ∫⁻ u in Ioc 0 η, f u
  let c := annulusKernelConstant d T decay m
  have hc : 0<c := annulusKernelConstant_pos _ _ _ _
  let J := (annulus d m).indicator (fun _ => (1:ℝ≥0∞))
  let inside (n : ℕ) := (ENNReal.ofReal (s n))⁻¹ * ∫⁻ u in U n, J (normalizedLag Z t u)
  obtain ⟨b,hb,hbnd⟩ := hpert (1/(2*((m:ℝ)+1))) (by positivity)
  obtain ⟨hs,hlim⟩ := lagScale_properties ht.1
  have hwindow : ∀ᶠ n in atTop, 2*s n < min 1 (min b η) := by
    apply (show Tendsto (fun n => 2*s n) atTop (𝓝 0) by simpa using hlim.const_mul 2).eventually_lt_const
    exact lt_min one_pos (lt_min hb hη)
  have hbound : ∀ᶠ n in atTop, inside n ≤ ENNReal.ofReal (4*sqrt (s n)/c)*M := by
    filter_upwards [hwindow] with n hn
    have hs' : 0<s n := (hs n).1
    have hcoef : 0 ≤ 4*sqrt (s n)/c := by positivity
    let a := s n*(4*sqrt (s n)/c)
    have h₁ : ∫⁻ u in U n, J (normalizedLag Z t u) ≤ ∫⁻ u in U n, ENNReal.ofReal a*f u := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (show MeasurableSet (U n) from measurableSet_Ioc)] with u hu
      by_cases hz : normalizedLag Z t u ∈ annulus d m
      · rw [show J (normalizedLag Z t u)=1 from indicator_of_mem hz _]
        have hu' := hs'.trans hu.1
        have hub : u≤min b t := le_min (hu.2.trans (hn.le.trans ((min_le_right _ _).trans (min_le_left _ _)))) (hu.2.trans (hs n).2)
        have H := perturbed_lag_lower hd hdecay hu' (hu.2.trans (hn.le.trans (min_le_left _ _)))
          (hub.trans ((min_le_right _ _).trans ht.2)) m _ _ hz (hbnd u ⟨hu',hub⟩)
        have hsq : sqrt u ≤ 2*sqrt (s n) := by
          nlinarith [sq_sqrt hu'.le,sq_sqrt hs'.le,hu.2,sqrt_nonneg u,sqrt_nonneg (s n)]
        have hfac := mul_le_mul hu.2 hsq (sqrt_nonneg u) (by linarith : 0≤2*s n)
        let k := diagonalKernel decay u (atTime X t-atTime X (t-u))
        have hk : 0≤k := mul_nonneg (exp_pos _).le (norm_nonneg _)
        have hk' : 1 ≤ a*k := by
          have H' : c ≤ (2*s n*(2*sqrt (s n)))*k := H.trans (mul_le_mul_of_nonneg_right hfac hk)
          change 1 ≤ s n*(4*sqrt (s n)/c)*k
          field_simp
          linarith
        simpa [f,k,ENNReal.ofReal_mul (show 0≤a from mul_nonneg hs'.le hcoef)] using ENNReal.ofReal_le_ofReal hk'
      · rw [show J (normalizedLag Z t u)=0 from indicator_of_notMem hz _]; exact bot_le
    have h₂ : (∫⁻ u in U n,f u) ≤ M := lintegral_mono_set (fun _ hu =>
      ⟨hs'.trans hu.1,hu.2.trans (hn.le.trans ((min_le_right _ _).trans (min_le_right _ _)))⟩)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h₁
    apply (mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))) (show 0≤(ENNReal.ofReal (s n))⁻¹ from bot_le)).trans_eq
    rw [show ENNReal.ofReal a=ENNReal.ofReal (s n)*ENNReal.ofReal (4*sqrt (s n)/c) from ENNReal.ofReal_mul hs'.le,
      ← mul_assoc,← mul_assoc,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hs').ne' ENNReal.ofReal_ne_top,one_mul]
  have hupp : Tendsto (fun n => ENNReal.ofReal (4*sqrt (s n)/c)*M) atTop (𝓝 0) := by
    have h : Tendsto (fun n => 4*sqrt (s n)/c) atTop (𝓝 0) := by simpa using ((continuous_sqrt.continuousAt.tendsto.comp hlim).const_mul 4).div_const c
    simpa using ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto _).comp h) (b := M) (Or.inr hfin)
  have hin : Tendsto inside atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hupp (Eventually.of_forall (fun _ => bot_le)) hbound
  have he (n : ℕ) : outsideFraction m n Z t + inside n=1 := by
    have hz : Measurable (normalizedLag Z t) := measurable_id.sqrt.inv.smul
      (measurable_const.sub (measurable_atTime_family (ht.1.le.trans ht.2) measurable_const (measurable_const.sub measurable_id)))
    have hj : Measurable (fun u => J (normalizedLag Z t u)) :=
      (measurable_const.indicator (measurableSet_annulus d m)).comp hz
    have hvol : volume (U n)=ENNReal.ofReal (s n) := by dsimp [U]; rw [Real.volume_Ioc]; congr 1; ring
    unfold outsideFraction
    change _ + (ENNReal.ofReal (s n))⁻¹ * _ = _
    rw [← mul_add,← lintegral_add_right _ hj]
    have heq (u : ℝ) : (annulus d m)ᶜ.indicator (fun _ => (1:ℝ≥0∞)) (normalizedLag Z t u)+J (normalizedLag Z t u)=1 := by
      by_cases h : normalizedLag Z t u ∈ annulus d m <;> simp [J,h]
    simp_rw [heq]
    rw [setLIntegral_const,one_mul,hvol,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (hs n).1).ne' ENNReal.ofReal_ne_top]
  have hsub (n : ℕ) : 1-inside n=outsideFraction m n Z t := by
    have hfinite : inside n≠⊤ := by intro h; simpa [h] using he n
    rw [← he n,ENNReal.add_sub_cancel_right hfinite]
  simpa only [Function.comp_def,hsub,tsub_zero] using (ENNReal.continuous_sub_left (a := 1) ENNReal.one_ne_top).continuousAt.tendsto.comp hin

end ParabolicKS
