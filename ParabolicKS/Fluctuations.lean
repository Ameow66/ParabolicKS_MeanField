module

public import ParabolicKS.InitialField
public import ParabolicKS.SmoothedNoiseSize

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace ParabolicKS

attribute [local instance] pathMeas pathBorel

def fluctuationSize {d N T χ R} (c : Continuum d T χ R) (mode : Convention) (ε h : ℝ)
    (X : Fin N → Path d T) (ξ : Fin N → Space d) :=
  ENNReal.ofReal (inversionConstant d)*
    ((initialHeatSize (densityLaw (c.density 0)) h ξ 0+initialHeatSize (densityLaw (c.density 0)) h ξ (π/2))+
      2*(heatWeightedNoise c mode ε h X 0+heatWeightedNoise c mode ε h X (π/2)))

theorem initialHeatSize_aemeasurable {d N Ω} [MeasurableSpace Ω] {P : Measure Ω}
    {ρ₀ : Space d → ℝ} (D : Drivers d N P ρ₀) (h a : ℝ) :
    AEMeasurable (fun ω => initialHeatSize (densityLaw ρ₀) h (fun i => D.initial i ω) a) P := by
  let μ := densityLaw ρ₀
  let : SFinite μ := by dsimp [μ,densityLaw]; infer_instance
  let Z i := (D.initial_law i).aemeasurable.mk (D.initial i)
  have hZ (i : Fin N) : Measurable (Z i) := (D.initial_law i).aemeasurable.measurable_mk
  have hm : Measurable (fun q : Ω × Space d => ENNReal.ofReal (heatMultiplier h q.2)*
      ENNReal.ofReal |initialCoefficient μ (fun i => Z i q.1) q.2 a|) :=
    (by unfold heatMultiplier; fun_prop : Measurable (fun q : Ω × Space d => ENNReal.ofReal (heatMultiplier h q.2))).mul
      ((continuous_abs.measurable.comp (measurable_initialCoefficient μ (fun i => (hZ i).comp measurable_fst)
        measurable_snd (measurable_const (a := a)))).ennreal_ofReal)
  apply (hm.lintegral_prod_right' (ν := volume)).aemeasurable.congr
  filter_upwards [ae_all_iff.2 (fun i => (D.initial_law i).aemeasurable.ae_eq_mk)] with ω hω
  change initialHeatSize μ h (fun i => Z i ω) a = _
  rw [← funext hω]

theorem heatWeightedNoise_aemeasurable {d N T χ R ε Ω} [MeasurableSpace Ω] {P : Measure Ω}
    {c : Continuum d T χ R} {mode} (sys : Coupling (N := N) P c mode ε) (hd : 2 ≤ d) (hN : 2 ≤ N)
    (hT : 0 ≤ T) (hχ : 0 ≤ χ) (hε : 0 < ε) (h a : ℝ) :
    AEMeasurable (fun ω => heatWeightedNoise c mode ε h (fun j => sys.particle j ω) a) P := by
  let Z i := (sys.particle_meas i).mk (sys.particle i)
  have hZ (i : Fin N) : Measurable (Z i) := (sys.particle_meas i).measurable_mk
  have hF : Measurable (fun q : Ω × Space d => frequencyMax c mode ε (fun j => Z j q.1) q.2 a) :=
    measurable_frequency_sup hd hN hT hχ hε c mode (fun j => (hZ j).comp measurable_fst)
      measurable_snd (measurable_const (a := a))
  have hm : Measurable (fun q : Ω × Space d => ENNReal.ofReal (heatMultiplier h q.2)*
      frequencyMax c mode ε (fun j => Z j q.1) q.2 a) :=
    (by unfold heatMultiplier; fun_prop : Measurable (fun q : Ω × Space d => ENNReal.ofReal (heatMultiplier h q.2))).mul hF
  apply (hm.lintegral_prod_right' (ν := volume)).aemeasurable.congr
  filter_upwards [ae_all_iff.2 (fun i => (sys.particle_meas i).ae_eq_mk)] with ω hω
  change heatWeightedNoise c mode ε h (fun i => Z i ω) a = _
  rw [← funext hω]

theorem fluctuationSize_aemeasurable {d N T χ R ε Ω} [MeasurableSpace Ω] {P : Measure Ω}
    {c : Continuum d T χ R} {mode} (sys : Coupling (N := N) P c mode ε) (hd : 2 ≤ d) (hN : 2 ≤ N)
    (hT : 0 ≤ T) (hχ : 0 ≤ χ) (hε : 0 < ε) (h : ℝ) :
    AEMeasurable (fun ω => fluctuationSize c mode ε h (fun j => sys.particle j ω) (fun i => sys.drivers.initial i ω)) P := by
  let I := initialHeatSize_aemeasurable sys.drivers h
  let W := heatWeightedNoise_aemeasurable sys hd hN hT hχ hε h
  exact aemeasurable_const.mul (((I 0).add (I (π/2))).add (aemeasurable_const.mul ((W 0).add (W (π/2)))))

theorem sum_lintegral_power {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U V : Ω → ℝ≥0∞}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) {p : ℝ} (hp : 0 ≤ p) :
    (∫⁻ ω, (U ω+V ω)^p ∂P) ≤ (2:ℝ≥0∞)^p*((∫⁻ ω,U ω^p ∂P)+(∫⁻ ω,V ω^p ∂P)) := by
  have h := lintegral_mono (μ := P) (fun ω => ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow (U ω) (V ω) hp)
  have hm : AEMeasurable (fun ω => U ω^p+V ω^p) P := (hU.pow_const p).add (hV.pow_const p)
  rw [lintegral_const_mul'' _ hm,lintegral_add_left' (hU.pow_const p)] at h
  exact h

def fluctuationScale (d N : ℕ) (h : ℝ) := (sqrt (N:ℝ))⁻¹*h^(-((d:ℝ)+1)/2)

theorem initialHeatSize_raw_moment {d N Ω} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ρ₀ : Space d → ℝ} (D : Drivers d N P ρ₀) (hN : 0 < N) {h : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (a : ℝ)
    {p : ℝ} (hp : 1 < p) :
    (∫⁻ ω,(initialHeatSize (densityLaw ρ₀) h (fun i => D.initial i ω) a)^p ∂P) ≤
      ENNReal.ofReal (2*exp (p^2/2))*(ENNReal.ofReal (π^((d:ℝ)/2)*fluctuationScale d N h))^p := by
  let I ω := initialHeatSize (densityLaw ρ₀) h (fun i => D.initial i ω) a
  let n := ENNReal.ofReal (sqrt N)
  have hn : 0 < sqrt (N:ℝ) := sqrt_pos.2 (by exact_mod_cast hN)
  have hn₀ : n ≠ 0 := (ENNReal.ofReal_pos.2 hn).ne'
  have hp₀ : 0 ≤ p := by linarith
  have hm := initialHeatSize_aemeasurable D h a
  have hbase := initialHeatSize_moment D hN hh a hp
  change (∫⁻ ω,(n*I ω)^p ∂P) ≤ _ at hbase
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀] at hbase
  have hImp : AEMeasurable (fun ω => I ω^p) P := hm.pow_const p
  rw [lintegral_const_mul'' _ hImp] at hbase
  have hmul := mul_le_mul_right hbase (n⁻¹^p)
  rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hp₀,
    ENNReal.inv_mul_cancel hn₀ (show n ≠ ⊤ from ENNReal.ofReal_ne_top), ENNReal.one_rpow] at hmul
  rw [one_mul] at hmul
  apply hmul.trans
  rw [mul_left_comm, ← ENNReal.mul_rpow_of_nonneg _ _ hp₀]
  apply mul_le_mul_right
  apply ENNReal.rpow_le_rpow _ hp₀
  change (ENNReal.ofReal (sqrt N))⁻¹*ENNReal.ofReal _ ≤ _
  rw [← ENNReal.ofReal_inv_of_pos hn, ← ENNReal.ofReal_mul (inv_nonneg.mpr hn.le)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.div_rpow pi_pos.le hh.le,div_eq_mul_inv,← Real.rpow_neg hh.le]
  unfold fluctuationScale
  have hscale := Real.rpow_le_rpow_of_exponent_ge hh hh₁
    (show -((d:ℝ)+1)/2 ≤ -((d:ℝ)/2) by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hscale (mul_nonneg (inv_nonneg.mpr hn.le) (rpow_nonneg pi_pos.le ((d:ℝ)/2)))]

end ParabolicKS
