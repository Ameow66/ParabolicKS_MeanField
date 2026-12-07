module

public import ParabolicKS.ExceptionalPaths

@[expose] public section
noncomputable section
open Real MeasureTheory
open scoped ENNReal

namespace ParabolicKS

theorem momentBound_of_normalised {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (hN : 0 < N) {r m p K : ℝ} (hm : 0 ≤ m) (hp : 0 < p) (hK : 0 ≤ K)
    {E Z : Ω → ℝ} (hE : AEMeasurable E P) (hZ : AEMeasurable Z P)
    (hE₀ : ∀ ω, 0 ≤ E ω) (hZ₀ : ∀ ω, 0 ≤ Z ω) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hZm : (∫⁻ ω,(ENNReal.ofReal (Z ω))^(m*p) ∂P) ≤ M)
    (hb : ∀ᵐ ω ∂P, E ω ≤ K*(N:ℝ)^(-r)*(Z ω)^m) :
    MomentBound p r (1+K*M.toReal^(1/p)) P N E := by
  let k := K*(N:ℝ)^(-r)
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hk : 0 ≤ k := mul_nonneg hK (rpow_nonneg hn.le _)
  have hpt : ∀ᵐ ω ∂P, ENNReal.ofReal ((E ω)^p) ≤ ENNReal.ofReal (k^p)*(ENNReal.ofReal (Z ω))^(m*p) := by
    filter_upwards [hb] with ω hw
    apply (ENNReal.ofReal_le_ofReal (rpow_le_rpow (hE₀ ω) hw hp.le)).trans_eq
    rw [mul_rpow hk (rpow_nonneg (hZ₀ ω) _),← rpow_mul (hZ₀ ω),ENNReal.ofReal_mul (rpow_nonneg hk _),
      ENNReal.ofReal_rpow_of_nonneg (hZ₀ ω) (mul_nonneg hm hp.le)]
  have hzmeas : AEMeasurable (fun ω => (ENNReal.ofReal (Z ω))^(m*p)) P :=
    hZ.ennreal_ofReal.pow_const _
  have hI := lintegral_mono_ae hpt
  rw [lintegral_const_mul'' _ hzmeas] at hI
  have HI := hI.trans (mul_le_mul_right hZm (ENNReal.ofReal (k^p)))
  have hpos : 0 ≤ᵐ[P] fun ω => (E ω)^p := ae_of_all _ (fun ω => rpow_nonneg (hE₀ ω) _)
  have hint : Integrable (fun ω => (E ω)^p) P := ⟨(hE.pow_const p).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hpos).2 (lt_of_le_of_lt HI (by finiteness))⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint hpos] at HI
  have hreal := ENNReal.toReal_mono (by finiteness : ENNReal.ofReal (k^p)*M ≠ ⊤) HI
  have hInt : 0 ≤ ∫ ω,(E ω)^p ∂P := integral_nonneg_of_ae hpos
  rw [ENNReal.toReal_ofReal hInt,ENNReal.toReal_mul,ENNReal.toReal_ofReal (rpow_nonneg hk _)] at hreal
  constructor
  · exact hint
  · apply (rpow_le_rpow hInt hreal (by positivity : 0≤1/p)).trans
    rw [mul_rpow (rpow_nonneg hk _) ENNReal.toReal_nonneg,← rpow_mul hk,
      show p*(1/p)=1 by field_simp,Real.rpow_one]
    dsimp only [k]
    nlinarith [rpow_nonneg hn.le (-r)]

end ParabolicKS
