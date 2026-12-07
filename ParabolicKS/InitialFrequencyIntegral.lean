module

public import ParabolicKS.InitialMoment
public import ParabolicKS.FrequencyIntegral
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace ParabolicKS

def initialCoefficient {d N} (μ : Measure (Space d)) (X : Fin N → Space d) (ζ : Space d) (a : ℝ) :=
  (N:ℝ)⁻¹*∑ i, (cos (a+inner ℝ ζ (X i)) - ∫ y, cos (a+inner ℝ ζ y) ∂μ)

theorem measurable_initialCoefficient {A : Type*} [MeasurableSpace A] {d N} (μ : Measure (Space d))
    [SFinite μ] {X : A → Fin N → Space d} (hX : ∀ i, Measurable (fun z => X z i))
    {ζ : A → Space d} (hζ : Measurable ζ) {a : A → ℝ} (ha : Measurable a) :
    Measurable (fun z => initialCoefficient μ (X z) (ζ z) (a z)) := by
  have hi : Continuous (fun q : Space d × Space d => inner ℝ q.1 q.2) := by fun_prop
  have h (i : Fin N) := (ha.add (hi.measurable.comp (hζ.prodMk (hX i)))).cos
  have hp : Measurable (fun q : A × Space d => cos (a q.1+inner ℝ (ζ q.1) q.2)) :=
    ((ha.comp measurable_fst).add (hi.measurable.comp ((hζ.comp measurable_fst).prodMk measurable_snd))).cos
  have hmean := (hp.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  exact measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun i _ => (h i).sub hmean)

def initialHeatSize {d N} (μ : Measure (Space d)) (h : ℝ) (X : Fin N → Space d) (a : ℝ) :=
  ∫⁻ ζ, ENNReal.ofReal (heatMultiplier h ζ)*ENNReal.ofReal |initialCoefficient μ X ζ a|

theorem initialHeatSize_moment {d N Ω} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ρ₀ : Space d → ℝ} (D : Drivers d N P ρ₀) (hN : 0 < N) {h : ℝ} (hh : 0 < h) (a : ℝ)
    {p : ℝ} (hp : 1 < p) :
    let μ := volume.withDensity (fun x => ENNReal.ofReal (ρ₀ x))
    (∫⁻ ω, (ENNReal.ofReal (sqrt N)*initialHeatSize μ h (fun i => D.initial i ω) a)^p ∂P) ≤
      ENNReal.ofReal (2*exp (p^2/2))*(ENNReal.ofReal ((π/h)^((d:ℝ)/2)))^p := by
  let μ := volume.withDensity (fun x => ENNReal.ofReal (ρ₀ x))
  let g (ζ : Space d) := ENNReal.ofReal (heatMultiplier h ζ)
  let ν := (volume : Measure (Space d)).withDensity g
  have hg : Measurable g := by dsimp [g,heatMultiplier]; fun_prop
  have hν : ν univ = ENNReal.ofReal ((π/h)^((d:ℝ)/2)) := by
    change (volume.withDensity g) univ = _
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ, ← heatMultiplier_mass d hh,
      ofReal_integral_eq_lintegral_ofReal (integrable_heatMultiplier d hh) (ae_of_all _ (fun ζ => (exp_pos _).le))]
  let Z i := (D.initial_law i).aemeasurable.mk (D.initial i)
  have hZ (i : Fin N) : Measurable (Z i) := (D.initial_law i).aemeasurable.measurable_mk
  have he : ∀ᵐ ω ∂P, (fun i => D.initial i ω) = (fun i => Z i ω) := by
    filter_upwards [ae_all_iff.2 (fun i => (D.initial_law i).aemeasurable.ae_eq_mk)] with ω hω
    exact funext hω
  let k := ENNReal.ofReal (sqrt N)
  let H (z : Ω × Space d) := k*ENNReal.ofReal |initialCoefficient μ (fun i => Z i z.1) z.2 a|
  have hH : Measurable H := measurable_const.mul ((continuous_abs.measurable.comp
    (measurable_initialCoefficient μ (fun i => (hZ i).comp measurable_fst) measurable_snd
      (measurable_const (a := a)))).ennreal_ofReal)
  have hp₀ : 0 ≤ p := by linarith
  have hm (ζ : Space d) : (∫⁻ ω, H (ω,ζ)^p ∂P) ≤ ENNReal.ofReal (2*exp (p^2/2)) := by
    let f (y : Space d) := cos (a+inner ℝ ζ y)
    have hf : Measurable f := by dsimp [f]; fun_prop
    let E (ω : Ω) := sqrt N*((N:ℝ)⁻¹*∑ i, (f (D.initial i ω)-(∫ v, f (D.initial i v) ∂P)))
    have h := initial_sqrtN_moment hN D f hf (fun y => abs_le.mp (abs_cos_le_one _)) p hp₀
    have hcent (i : Fin N) : (∫ v, f (D.initial i v) ∂P) = ∫ y, f y ∂μ :=
      (D.initial_law i).integral_comp hf.aestronglyMeasurable
    have hpow : (fun ω => H (ω,ζ)^p) =ᵐ[P] fun ω => ENNReal.ofReal (|E ω|^p) := by
      filter_upwards [he] with ω hω
      dsimp only [E]
      simp_rw [hcent]
      change (k*ENNReal.ofReal |initialCoefficient μ (fun i => Z i ω) ζ a|)^p =
        ENNReal.ofReal (|sqrt N*initialCoefficient μ (fun i => D.initial i ω) ζ a|^p)
      rw [hω,abs_mul,abs_of_nonneg (sqrt_nonneg _),
        ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (sqrt_nonneg _) (abs_nonneg _)) hp₀,
        ENNReal.ofReal_mul (sqrt_nonneg _)]
    rw [lintegral_congr_ae hpow, ← ofReal_integral_eq_lintegral_ofReal h.1
      (ae_of_all _ fun ω => rpow_nonneg (abs_nonneg _) _)]
    exact ENNReal.ofReal_le_ofReal h.2
  have hfreq := frequency_integral_moment (ν := ν) hH hp hm
  rw [hν] at hfreq
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hfreq
  filter_upwards [he] with ω hω
  change (k*initialHeatSize μ h (fun i => D.initial i ω) a)^p = _
  rw [hω]
  congr 1
  have hC : Measurable (fun ζ => ENNReal.ofReal |initialCoefficient μ (fun i => Z i ω) ζ a|) :=
    (continuous_abs.measurable.comp (measurable_initialCoefficient (A := Space d)
      (X := fun _ i => Z i ω) (ζ := id) (a := fun _ => a) μ (fun _ => measurable_const) measurable_id
      measurable_const)).ennreal_ofReal
  change k*initialHeatSize μ h (fun i => Z i ω) a =
    ∫⁻ ζ, k*ENNReal.ofReal |initialCoefficient μ (fun i => Z i ω) ζ a| ∂volume.withDensity g
  rw [lintegral_const_mul _ hC,lintegral_withDensity_eq_lintegral_mul _ hg hC]
  rfl

end ParabolicKS
