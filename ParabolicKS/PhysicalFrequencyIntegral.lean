module

public import ParabolicKS.FrequencyIntegral
public import ParabolicKS.FrequencyMeasurable

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped ENNReal

namespace ParabolicKS

attribute [local instance] pathMeas pathBorel

def frequencyMax {d N T χ R} (c : Continuum d T χ R) (mode : Convention) (ε : ℝ)
    (X : Fin N → Path d T) (ζ : Space d) (a : ℝ) :=
  ⨆ t : Time T, ENNReal.ofReal |meanCosineResidual c mode ε X ζ a t|

/-- This integrates the very same continuous residual computed from the actual particle
positions. The frequency measure and normalization may be chosen separately. -/
theorem physical_frequency_integral_moment {d N T χ R ε Ω} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : Continuum d T χ R} {mode} (sys : Coupling (N := N) P c mode ε)
    (hd : 2 ≤ d) (hN : 2 ≤ N) (hT : 0 < T) (hχ : 0 ≤ χ) (hε : 0 < ε) (a : ℝ)
    (ν : Measure (Space d)) [SFinite ν] {σ : Space d → ℝ} (hσ : Measurable σ)
    (hpos : ∀ ζ, 0 < σ ζ) (hvar : ∀ ζ, (‖ζ‖^2/N)*T ≤ (σ ζ)^2) {p : ℝ} (hp : 1 < p) :
    (∫⁻ ω, (∫⁻ ζ, frequencyMax c mode ε (fun j => sys.particle j ω) ζ a /
      ENNReal.ofReal (sqrt 2*σ ζ) ∂ν)^p ∂P) ≤
      ENNReal.ofReal ((2*exp (1/2))*p*Gamma p)*(ν univ)^p := by
  let Z i := (sys.particle_meas i).mk (sys.particle i)
  have hZ (i : Fin N) : Measurable (Z i) := (sys.particle_meas i).measurable_mk
  have hX : ∀ᵐ ω ∂P, (fun i => sys.particle i ω) = (fun i => Z i ω) := by
    filter_upwards [ae_all_iff.2 (fun i => (sys.particle_meas i).ae_eq_mk)] with ω hω
    exact funext hω
  let H (q : Ω × Space d) := frequencyMax c mode ε (fun j => Z j q.1) q.2 a /
    ENNReal.ofReal (sqrt 2*σ q.2)
  have hH : Measurable H := (measurable_frequency_sup hd hN hT.le hχ hε c mode
    (fun j => (hZ j).comp measurable_fst) measurable_snd (measurable_const (a := a))).div
    ((measurable_const.mul (hσ.comp measurable_snd)).ennreal_ofReal)
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hm (ζ : Space d) : (∫⁻ ω, (H (ω,ζ))^p ∂P) ≤ ENNReal.ofReal ((2*exp (1/2))*p*Gamma p) := by
    refine le_trans (le_of_eq (lintegral_congr_ae ?_))
      (continuous_frequency_max_moment sys hd hN hT hχ hε ζ a (hpos ζ) (hvar ζ) hp₀)
    filter_upwards [hX] with ω hω
    rw [hω]
    have hs : 0 < sqrt (2:ℝ)*σ ζ := mul_pos (sqrt_pos.2 (by norm_num)) (hpos ζ)
    dsimp only [H,frequencyMax]
    rw [ENNReal.iSup_div,ENNReal.iSup_rpow_of_pos hp₀]
    apply iSup_congr
    intro t
    rw [← ENNReal.ofReal_div_of_pos hs, ENNReal.ofReal_rpow_of_nonneg (div_nonneg (abs_nonneg _) hs.le) hp₀.le]
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (frequency_integral_moment hH hp hm)
  filter_upwards [hX] with ω hω
  rw [hω]

end ParabolicKS
