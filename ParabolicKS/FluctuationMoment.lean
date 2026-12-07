module

public import ParabolicKS.Fluctuations

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace ParabolicKS

theorem fluctuation_moment {d : ℕ} {T p : ℝ} (hd : 2 ≤ d) (hT : 0 < T) (hp : 1 < p) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {N χ R ε h Ω} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {c : Continuum d T χ R} {mode} (sys : Coupling (N := N) P c mode ε),
      2 ≤ N → 0 ≤ χ → 0 < ε → 0 < h → h ≤ 1 →
      (∫⁻ ω,(fluctuationSize c mode ε h (fun i => sys.particle i ω) (fun i => sys.drivers.initial i ω))^p ∂P) ≤
        C*(ENNReal.ofReal (fluctuationScale d N h))^p := by
  let k := (2:ℝ≥0∞)^p
  let j := ENNReal.ofReal (inversionConstant d)^p
  let a := ENNReal.ofReal (2*exp (p^2/2))*(ENNReal.ofReal (π^((d:ℝ)/2)))^p
  let b := ENNReal.ofReal ((2*exp (1/2))*p*Gamma p)*(ENNReal.ofReal (sqrt 2*sqrt T*frequencyMassConstant d))^p
  have hp₀ : 0 ≤ p := by linarith
  refine ⟨j*(k*(k*(a+a)+k*(k*(b+b)))),?_,?_⟩
  · dsimp [j,k,a,b]; finiteness
  intro N χ R ε h Ω _ P _ c mode sys hN hχ hε hh hh₁
  let I (u : ℝ) (ω : Ω) := initialHeatSize (densityLaw (c.density 0)) h (fun i => sys.drivers.initial i ω) u
  let W (u : ℝ) (ω : Ω) := heatWeightedNoise c mode ε h (fun i => sys.particle i ω) u
  let S := (ENNReal.ofReal (fluctuationScale d N h))^p
  have hI u : AEMeasurable (I u) P := initialHeatSize_aemeasurable sys.drivers h u
  have hW u : AEMeasurable (W u) P := heatWeightedNoise_aemeasurable sys hd hN hT.le hχ hε h u
  have hIm u : (∫⁻ ω,(I u ω)^p ∂P) ≤ a*S := by
    apply (initialHeatSize_raw_moment sys.drivers (by omega) hh hh₁ u hp).trans_eq
    rw [ENNReal.ofReal_mul (rpow_nonneg pi_pos.le _),ENNReal.mul_rpow_of_nonneg _ _ hp₀]
    dsimp only [a,S]; ring
  have hWm u : (∫⁻ ω,(W u ω)^p ∂P) ≤ b*S := by
    apply (heatWeightedNoise_moment sys hd hN hT hχ hε hh hh₁ u hp).trans_eq
    have hfreq : 0 ≤ frequencyMassConstant d := by unfold frequencyMassConstant; positivity
    rw [show sqrt 2*sqrt (T/N)*(frequencyMassConstant d*h^(-((d:ℝ)+1)/2)) =
        (sqrt 2*sqrt T*frequencyMassConstant d)*fluctuationScale d N h by
          rw [sqrt_div hT.le]; unfold fluctuationScale; ring,
      ENNReal.ofReal_mul (show 0 ≤ sqrt 2*sqrt T*frequencyMassConstant d by positivity),ENNReal.mul_rpow_of_nonneg _ _ hp₀]
    dsimp only [b,S]; ring
  let U ω := I 0 ω+I (π/2) ω
  let V ω := W 0 ω+W (π/2) ω
  have hU : AEMeasurable U P := (hI 0).add (hI (π/2))
  have hV : AEMeasurable V P := (hW 0).add (hW (π/2))
  have hUm : (∫⁻ ω,(U ω)^p ∂P) ≤ k*(a+a)*S := by
    apply (sum_lintegral_power (hI 0) (hI (π/2)) hp₀).trans
    exact (mul_le_mul_right (add_le_add (hIm 0) (hIm (π/2))) k).trans_eq (by ring)
  have hVm : (∫⁻ ω,(V ω)^p ∂P) ≤ k*(b+b)*S := by
    apply (sum_lintegral_power (hW 0) (hW (π/2)) hp₀).trans
    exact (mul_le_mul_right (add_le_add (hWm 0) (hWm (π/2))) k).trans_eq (by ring)
  let Z ω := (2:ℝ≥0∞)*V ω
  have hZ : AEMeasurable Z P := aemeasurable_const.mul hV
  have hZm : (∫⁻ ω,(Z ω)^p ∂P) ≤ k*(k*(b+b))*S := by
    simp only [Z,ENNReal.mul_rpow_of_nonneg _ _ hp₀]
    rw [lintegral_const_mul'' _ (hV.pow_const p)]
    exact (mul_le_mul_right hVm k).trans_eq (by ring)
  change (∫⁻ ω,(ENNReal.ofReal (inversionConstant d)*(U ω+Z ω))^p ∂P) ≤ _
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀]
  have hUZ : AEMeasurable (fun ω => (U ω+Z ω)^p) P := (hU.add hZ).pow_const p
  rw [lintegral_const_mul'' _ hUZ]
  have H := (sum_lintegral_power hU hZ hp₀).trans (mul_le_mul_right (add_le_add hUm hZm) k)
  exact (mul_le_mul_right H j).trans_eq (by ring)

end ParabolicKS
