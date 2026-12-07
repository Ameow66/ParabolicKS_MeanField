module

public import ParabolicKS.PhysicalFrequencyIntegral
public import ParabolicKS.GaussianFrequencyMass

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal

namespace ParabolicKS

attribute [local instance] pathMeas pathBorel

/-- The spatial supremum of a Fourier inversion is bounded by the integral of the
absolute coefficients. Time has already been maximized, jointly for each frequency. -/
def heatWeightedNoise {d N T χ R} (c : Continuum d T χ R) (mode : Convention)
    (ε h : ℝ) (X : Fin N → Path d T) (a : ℝ) :=
  ∫⁻ ζ : Space d, ENNReal.ofReal (heatMultiplier h ζ)*frequencyMax c mode ε X ζ a

/-- Full-frequency moment, with the N, h and T scales explicit. It holds for both choices
of self history. A fixed phase offset suffices for each of the two Fourier components. -/
theorem heatWeightedNoise_moment {d N T χ R ε h Ω} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : Continuum d T χ R} {mode} (sys : Coupling (N := N) P c mode ε)
    (hd : 2 ≤ d) (hN : 2 ≤ N) (hT : 0 < T) (hχ : 0 ≤ χ) (hε : 0 < ε)
    (hh : 0 < h) (hh₁ : h ≤ 1) (a : ℝ) {p : ℝ} (hp : 1 < p) :
    (∫⁻ ω, (heatWeightedNoise c mode ε h (fun j => sys.particle j ω) a)^p ∂P) ≤
      ENNReal.ofReal ((2*exp (1/2))*p*Gamma p)*
      (ENNReal.ofReal (sqrt 2*sqrt (T/N)*(frequencyMassConstant d*h^(-((d:ℝ)+1)/2))))^p := by
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  let k := sqrt (2:ℝ)*sqrt (T/N)
  let σ (ζ : Space d) := sqrt (T/N)*(1+‖ζ‖)
  have hk : 0 < k := mul_pos (sqrt_pos.2 (by norm_num)) (sqrt_pos.2 (div_pos hT hn))
  have hσ (ζ : Space d) : 0 < σ ζ := mul_pos (sqrt_pos.2 (div_pos hT hn)) (by positivity)
  have hD (ζ : Space d) : 0 < sqrt (2:ℝ)*σ ζ := mul_pos (sqrt_pos.2 (by norm_num)) (hσ ζ)
  have hvar (ζ : Space d) : (‖ζ‖^2/N)*T ≤ (σ ζ)^2 := by
    change _ ≤ (sqrt (T/N)*(1+‖ζ‖))^2
    rw [mul_pow,sq_sqrt (div_pos hT hn).le]
    calc
      _ = T/N*‖ζ‖^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg ζ]) (div_pos hT hn).le
  let w (ζ : Space d) := ENNReal.ofReal (heatMultiplier h ζ)*ENNReal.ofReal (sqrt 2*σ ζ)
  have hw : Measurable w := by dsimp [w,heatMultiplier,σ]; fun_prop
  let ν := (volume : Measure (Space d)).withDensity w
  have hν : ν univ ≤ ENNReal.ofReal (k*(frequencyMassConstant d*h^(-((d:ℝ)+1)/2))) := by
    have he (ζ : Space d) : w ζ = ENNReal.ofReal k*ENNReal.ofReal (frequencyWeight h ζ) := by
      dsimp only [w]
      rw [← ENNReal.ofReal_mul (show 0 ≤ heatMultiplier h ζ from (exp_pos _).le),
        ← ENNReal.ofReal_mul hk.le]
      congr 1
      unfold frequencyWeight
      dsimp [σ,k]; ring
    change (volume.withDensity w) univ ≤ _
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    simp_rw [he]
    rw [lintegral_const_mul _ (measurable_frequencyWeight d h).ennreal_ofReal,
      ENNReal.ofReal_mul hk.le]
    apply mul_le_mul_right _ _
    simpa [frequencyMeasure,withDensity_apply _ MeasurableSet.univ] using frequencyMeasure_mass d hh hh₁
  have hbase := physical_frequency_integral_moment sys hd hN hT hχ hε a ν (σ := σ)
    (by dsimp [σ]; fun_prop) hσ hvar hp
  have heq (X : Fin N → Path d T) : heatWeightedNoise c mode ε h X a =
      ∫⁻ ζ, frequencyMax c mode ε X ζ a / ENNReal.ofReal (sqrt 2*σ ζ) ∂ν := by
    have hF : Measurable (fun ζ => frequencyMax c mode ε X ζ a) :=
      measurable_frequency_sup (A := Space d) (X := fun _ => X) (ζ := id) (a := fun _ => a)
        hd hN hT.le hχ hε c mode (fun i => measurable_const (a := X i)) measurable_id measurable_const
    have hquot := hF.div (show Measurable (fun ζ => ENNReal.ofReal (sqrt 2*σ ζ)) by dsimp [σ]; fun_prop)
    change Measurable (fun ζ => frequencyMax c mode ε X ζ a / ENNReal.ofReal (sqrt 2*σ ζ)) at hquot
    rw [show ν = volume.withDensity w from rfl,lintegral_withDensity_eq_lintegral_mul _ hw hquot]
    apply lintegral_congr
    intro ζ
    let D := ENNReal.ofReal (sqrt (2:ℝ)*σ ζ)
    let M := frequencyMax c mode ε X ζ a
    change ENNReal.ofReal (heatMultiplier h ζ)*M = (ENNReal.ofReal (heatMultiplier h ζ)*D)*(M/D)
    rw [mul_assoc, mul_comm D (M/D), ENNReal.div_mul_cancel (ENNReal.ofReal_pos.2 (hD ζ)).ne'
      ENNReal.ofReal_ne_top]
  simp_rw [heq]
  exact hbase.trans (mul_le_mul_right (ENNReal.rpow_le_rpow hν (by linarith : 0 ≤ p)) _)

end ParabolicKS
