module

public import ParabolicKS.EmpiricalInversion
public import ParabolicKS.InitialFrequencyIntegral

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace ParabolicKS

theorem particle_initial_eq {d N T χ R ε Ω} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : Continuum d T χ R} {mode} (sys : Coupling (N := N) P c mode ε)
    (hT : 0 ≤ T) : ∀ᵐ ω ∂P, ∀ i, atTime (sys.particle i ω) 0 = sys.drivers.initial i ω := by
  have hB := ae_all_iff.2 (fun i : Fin N => ae_all_iff.2 (fun k : Fin d =>
    (sys.drivers.brownian i k).eval_zero_ae_eq_zero))
  filter_upwards [sys.particle_eq,hB] with ω hω hβ i
  have hz : sys.drivers.motion i 0 ω = 0 := by ext k; exact hβ i k
  have t₀ : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT⟩
  simpa [atTime,t₀,hz] using hω i ⟨0,t₀⟩

private theorem mean_heat_inversion {d} (μ : Measure (Space d)) [IsFiniteMeasure μ] {h : ℝ}
    (hh : 0 < h) (x : Space d) :
    (∫ y, heat d h (x-y) ∂μ) = inversionConstant d * ∫ ζ, heatMultiplier h ζ *
      ∫ y, cos (inner ℝ (x-y) ζ) ∂μ := by
  let F (z : Space d × Space d) := heatMultiplier h z.2*cos (inner ℝ (x-z.1) z.2)
  have hm : Measurable F := by dsimp [F,heatMultiplier]; fun_prop
  have hi : Integrable F (μ.prod volume) := by
    apply ((integrable_heatMultiplier d hh).comp_snd (μ := μ)).mono' hm.aestronglyMeasurable
    apply ae_of_all
    intro z
    have hg : 0 ≤ heatMultiplier h z.2 := (exp_pos _).le
    change |heatMultiplier h z.2*cos _| ≤ _
    rw [abs_mul,abs_of_nonneg hg]; exact mul_le_of_le_one_right hg (abs_cos_le_one _)
  simp_rw [heat_inversion hh, integral_const_mul]
  congr 1
  have he := integral_integral_swap (f := fun y ζ => F (y,ζ)) hi
  simpa only [F,integral_const_mul] using he

theorem initialCoefficient_offset {d N} (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (X : Fin N → Space d) (ζ : Space d) (a : ℝ) :
    initialCoefficient μ X ζ a = cos a*initialCoefficient μ X ζ 0 +
      sin a*initialCoefficient μ X ζ (π/2) := by
  let f (v : ℝ) (y : Space d) := cos (v+inner ℝ ζ y)
  have he (y : Space d) : f a y = cos a*f 0 y+sin a*f (π/2) y := by
    simp only [f,cos_add,cos_pi_div_two,sin_pi_div_two,cos_zero,sin_zero]; ring
  have hi (v : ℝ) : Integrable (f v) μ := (integrable_const (1:ℝ)).mono'
    (by dsimp [f]; fun_prop) (ae_of_all _ fun y => abs_cos_le_one _)
  have hμ : (∫ y, f a y ∂μ) = cos a*(∫ y, f 0 y ∂μ)+sin a*(∫ y, f (π/2) y ∂μ) := by
    simp_rw [he,integral_add ((hi 0).const_mul _) ((hi (π/2)).const_mul _), integral_const_mul]
  have h (i : Fin N) : f a (X i)-(∫ y, f a y ∂μ) =
      cos a*(f 0 (X i)-(∫ y, f 0 y ∂μ))+sin a*(f (π/2) (X i)-(∫ y, f (π/2) y ∂μ)) := by
    rw [he,hμ]; ring
  change (N:ℝ)⁻¹*(∑ i, (f a (X i)-(∫ y, f a y ∂μ))) = _
  simp_rw [h,Finset.sum_add_distrib,← Finset.mul_sum]
  unfold initialCoefficient; dsimp only [f]; ring

theorem initial_inversion {d N} (hN : 0 < N) (μ : Measure (Space d)) [IsFiniteMeasure μ]
    {h : ℝ} (hh : 0 < h) (X : Fin N → Space d) (x : Space d) :
    (N:ℝ)⁻¹*(∑ i, heat d h (x-X i))-(∫ y, heat d h (x-y) ∂μ) =
      inversionConstant d*∫ ζ, heatMultiplier h ζ*initialCoefficient μ X ζ (-inner ℝ x ζ) := by
  let f (ζ y : Space d) := cos (inner ℝ (x-y) ζ)
  let G := heatMultiplier (d := d) h
  have hf (ζ y : Space d) : cos (-inner ℝ x ζ + inner ℝ ζ y) = f ζ y := by
    rw [show -inner ℝ x ζ+inner ℝ ζ y = -(inner ℝ (x-y) ζ) by rw [inner_sub_left,real_inner_comm ζ y]; ring,cos_neg]
  have hB : Integrable (fun ζ => G ζ*∫ y, f ζ y ∂μ) := by
    let F (z : Space d × Space d) := G z.2*f z.2 z.1
    have hm : Measurable F := by change Measurable (fun z : Space d × Space d => exp (-h*‖z.2‖^2)*cos (inner ℝ (x-z.1) z.2)); fun_prop
    have hi : Integrable F (μ.prod volume) := by
      apply ((integrable_heatMultiplier d hh).comp_snd (μ := μ)).mono' hm.aestronglyMeasurable
      apply ae_of_all
      intro z
      have hpos : 0 ≤ G z.2 := (exp_pos _).le
      change |G z.2*f z.2 z.1| ≤ _
      rw [abs_mul,abs_of_nonneg hpos]; exact mul_le_of_le_one_right hpos (abs_cos_le_one _)
    simpa only [F,integral_const_mul] using hi.integral_prod_right
  have hF (i : Fin N) : Integrable (fun ζ => G ζ*f ζ (X i)) := integrable_multiplier_cos hh (by fun_prop)
  have hcoef (ζ : Space d) : G ζ*initialCoefficient μ X ζ (-inner ℝ x ζ) =
      (N:ℝ)⁻¹*∑ i, (G ζ*f ζ (X i)-G ζ*∫ y, f ζ y ∂μ) := by
    simp only [initialCoefficient,hf,← mul_sub,← Finset.mul_sum]; ring
  have hsum (i : Fin N) : Integrable (fun ζ => G ζ*f ζ (X i)-G ζ*∫ y, f ζ y ∂μ) := (hF i).sub hB
  rw [mean_heat_inversion μ hh x]
  change _ = inversionConstant d*∫ ζ, G ζ*initialCoefficient μ X ζ (-inner ℝ x ζ)
  simp_rw [hcoef,integral_const_mul,integral_finsetSum Finset.univ (fun i _ => hsum i)]
  simp_rw [integral_sub (hF _) hB,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp_rw [heat_inversion hh, ← Finset.mul_sum]
  change (N:ℝ)⁻¹*(inversionConstant d*_) - inversionConstant d*_ = _
  dsimp only [G,f]
  field_simp [show (N:ℝ) ≠ 0 by positivity]

end ParabolicKS
