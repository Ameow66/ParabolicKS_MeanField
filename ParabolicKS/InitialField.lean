module

public import ParabolicKS.InitialInversion

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace ParabolicKS

theorem initial_field_le {d N} (hN : 0 < N) (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) (X : Fin N → Space d) (x : Space d) :
    ENNReal.ofReal |(N:ℝ)⁻¹*(∑ i, heat d (h+t) (x-X i))-(∫ y, heat d (h+t) (x-y) ∂μ)| ≤
      ENNReal.ofReal (inversionConstant d)*(initialHeatSize μ h X 0+initialHeatSize μ h X (π/2)) := by
  have hh' : 0 < h+t := by linarith
  let g (ζ : Space d) := ENNReal.ofReal (heatMultiplier h ζ)
  let C (a : ℝ) (ζ : Space d) := ENNReal.ofReal |initialCoefficient μ X ζ a|
  let f (ζ : Space d) := heatMultiplier (h+t) ζ*initialCoefficient μ X ζ (-inner ℝ x ζ)
  have hC (a : ℝ) : Measurable (C a) :=
    (continuous_abs.measurable.comp (measurable_initialCoefficient (X := fun _ : Space d => X)
      (ζ := id) (a := fun _ => a) μ (fun _ => measurable_const) measurable_id measurable_const)).ennreal_ofReal
  have hg : Measurable g := by dsimp [g,heatMultiplier]; fun_prop
  have hpt (ζ : Space d) : ‖f ζ‖ₑ ≤ g ζ*C 0 ζ+g ζ*C (π/2) ζ := by
    let a := -inner ℝ x ζ
    let D (b : ℝ) := initialCoefficient μ X ζ b
    have hD : |D a| ≤ |D 0|+|D (π/2)| := by
      rw [show D a = _ from initialCoefficient_offset μ X ζ a]
      refine (abs_add_le ..).trans ?_
      simp only [abs_mul]
      exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))
        (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _))
    have hG : heatMultiplier (h+t) ζ ≤ heatMultiplier h ζ :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
    have hgn : 0 ≤ heatMultiplier h ζ := (exp_pos _).le
    rw [Real.eNorm_eq_ofReal_abs]
    change ENNReal.ofReal |heatMultiplier (h+t) ζ*D a| ≤ _
    rw [abs_mul, abs_of_nonneg (show 0 ≤ heatMultiplier (h+t) ζ from (exp_pos _).le)]
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul hG hD (abs_nonneg _) hgn)).trans_eq ?_
    rw [ENNReal.ofReal_mul hgn,ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),mul_add]
  have hint := (eNorm_integral_le_lintegral_eNorm (μ := volume) f).trans (lintegral_mono hpt)
  have hm₀ : Measurable (fun ζ => g ζ*C 0 ζ) := hg.mul (hC 0)
  rw [Real.eNorm_eq_ofReal_abs,lintegral_add_left hm₀] at hint
  have hc : 0 ≤ inversionConstant d := by unfold inversionConstant; positivity
  rw [initial_inversion hN μ hh' X x,abs_mul,abs_of_nonneg hc,ENNReal.ofReal_mul hc]
  exact mul_le_mul_right hint _

def densityLaw {d} (ρ : Space d → ℝ) : Measure (Space d) :=
  volume.withDensity (fun x => ENNReal.ofReal (ρ x))

theorem densityLaw_prob {d T χ R} (c : Continuum d T χ R) {s : ℝ} (hs : s ∈ Icc 0 T) :
    IsProbabilityMeasure (densityLaw (c.density s)) := by
  constructor
  simpa only [densityLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] using c.density_mass s hs

theorem densityLaw_integral {d T χ R} (c : Continuum d T χ R) {s : ℝ} (hs : s ∈ Icc 0 T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Space d → E) :
    (∫ y, f y ∂densityLaw (c.density s)) = ∫ y, c.density s y • f y := by
  have hm := c.density_meas.comp ((measurable_const (a := s)).prodMk measurable_id)
  unfold densityLaw
  rw [integral_withDensity_eq_integral_toReal_smul (show Measurable (fun y => ENNReal.ofReal (c.density s y)) from hm.ennreal_ofReal)
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [c.density_nonneg s hs] with y hy
  rw [ENNReal.toReal_ofReal hy]

theorem physical_initial_field_le {d N T χ R ε h Ω} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : Continuum d T χ R} {mode} (sys : Coupling (N := N) P c mode ε)
    (hN : 0 < N) (hT : 0 ≤ T) (hh : 0 < h) :
    ∀ᵐ ω ∂P, ∀ (t : Time T) (x : Space d),
      ENNReal.ofReal |smoothedCloud (h+t.val) (fun i => sys.particle i ω) 0 x -
        evolve (h+t.val) (c.density 0) x| ≤ ENNReal.ofReal (inversionConstant d)*
        (initialHeatSize (densityLaw (c.density 0)) h (fun i => sys.drivers.initial i ω) 0+
         initialHeatSize (densityLaw (c.density 0)) h (fun i => sys.drivers.initial i ω) (π/2)) := by
  have hzero : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT⟩
  let := densityLaw_prob c hzero
  filter_upwards [particle_initial_eq sys hT] with ω hω t x
  have hu : 0 < h+t.val := add_pos_of_pos_of_nonneg hh t.prop.1
  have he : evolve (h+t.val) (c.density 0) x =
      ∫ y, heat d (h+t.val) (x-y) ∂densityLaw (c.density 0) := by
    rw [densityLaw_integral c hzero,evolve,ite_eq_right hu.ne']
    apply integral_congr_ae; exact ae_of_all _ (fun y => mul_comm _ _)
  simp only [smoothedCloud,he,hω]
  exact initial_field_le hN _ hh t.prop.1 _ x

end ParabolicKS
