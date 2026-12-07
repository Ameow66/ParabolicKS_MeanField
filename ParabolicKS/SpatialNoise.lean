module

public import ParabolicKS.DampedPhase
public import ParabolicKS.SmoothedNoiseSize

@[expose] public section
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal

namespace ParabolicKS

private theorem cos_shift (a y : ℝ) :
    cos (a+y) = cos a*cos (0+y)+sin a*cos (π/2+y) := by
  simp only [zero_add,cos_add,cos_pi_div_two,sin_pi_div_two]; ring

private theorem sin_shift (a y : ℝ) :
    sin (a+y) = cos a*sin (0+y)+sin a*sin (π/2+y) := by
  simp only [zero_add,sin_add,cos_pi_div_two,sin_pi_div_two]; ring

theorem dampedPhase_offset {d N T χ R ε} (hd : 2 ≤ d) (hN : 2 ≤ N) (hχ : 0 ≤ χ) (hε : 0 < ε)
    (c : Continuum d T χ R) (mode : Convention) (X : Fin N → Path d T) (ζ : Space d) (a : ℝ) (t : Time T) :
    dampedPhase c mode ε X ζ a t =
      cos a*dampedPhase c mode ε X ζ 0 t + sin a*dampedPhase c mode ε X ζ (π/2) t := by
  let w := dampingWeight (‖ζ‖^2) t.val
  let B := empiricalSineDrift c mode ε X ζ
  have hw : Continuous w := by change Continuous (fun s : ℝ => exp ((s-t.val)*‖ζ‖^2)); fun_prop
  have hI (v : ℝ) : IntervalIntegrable (fun r => w r*B v r) volume 0 t.val :=
    (intervalIntegrable_empiricalSineDrift hd hN hχ hε c mode X ζ v t).continuousOn_mul hw.continuousOn
  have hcos (r : ℝ) : empiricalCos X ζ a r = cos a*empiricalCos X ζ 0 r +
      sin a*empiricalCos X ζ (π/2) r := by
    unfold empiricalCos phaseAt
    simp only [cos_shift a,Finset.sum_add_distrib,← Finset.mul_sum]
    ring
  have hsin (r : ℝ) : B a r = cos a*B 0 r+sin a*B (π/2) r := by
    dsimp only [B,empiricalSineDrift,phaseAt]
    simp only [sin_shift a,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
    ring
  have hint : (∫ r in (0:ℝ)..t.val, w r*B a r) =
      cos a*(∫ r in (0:ℝ)..t.val, w r*B 0 r)+sin a*(∫ r in (0:ℝ)..t.val, w r*B (π/2) r) := by
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hI 0).const_mul _) ((hI (π/2)).const_mul _)]
    apply intervalIntegral.integral_congr
    intro r _
    change w r*B a r = cos a*(w r*B 0 r)+sin a*(w r*B (π/2) r)
    rw [hsin]
    ring
  simp only [dampedPhase,hcos]
  change _ - _ + (∫ r in (0:ℝ)..t.val, w r*B a r) = _
  rw [hint]
  dsimp only [w,B]; ring

theorem dampedPhase_any_offset_le {d N T χ R ε} (hd : 2 ≤ d) (hN : 2 ≤ N) (hχ : 0 ≤ χ) (hε : 0 < ε)
    (c : Continuum d T χ R) (mode : Convention) (X : Fin N → Path d T) (ζ : Space d) (a : ℝ) (t : Time T) :
    ENNReal.ofReal |dampedPhase c mode ε X ζ a t| ≤
      2*(frequencyMax c mode ε X ζ 0 + frequencyMax c mode ε X ζ (π/2)) := by
  let D v := dampedPhase c mode ε X ζ v t
  have h : |D a| ≤ |D 0|+|D (π/2)| := by
    rw [show D a = _ from dampedPhase_offset hd hN hχ hε c mode X ζ a t]
    refine (abs_add_le ..).trans ?_
    simp only [abs_mul]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))
      (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _))
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),mul_add]
  exact add_le_add (dampedPhase_le hd hN hχ hε c mode X ζ 0 t) (dampedPhase_le hd hN hχ hε c mode X ζ (π/2) t)

def spatialNoise {d N T χ R} (c : Continuum d T χ R) (mode : Convention) (ε h : ℝ)
    (X : Fin N → Path d T) (t : Time T) (x : Space d) :=
  inversionConstant d * ∫ ζ, heatMultiplier h ζ*dampedPhase c mode ε X ζ (-(inner ℝ x ζ)) t

theorem spatialNoise_le {d N T χ R ε} (hd : 2 ≤ d) (hN : 2 ≤ N) (hχ : 0 ≤ χ) (hε : 0 < ε)
    (c : Continuum d T χ R) (mode : Convention) (h : ℝ) (X : Fin N → Path d T) (t : Time T) (x : Space d) :
    ENNReal.ofReal |spatialNoise c mode ε h X t x| ≤
      ENNReal.ofReal (inversionConstant d)*2*(heatWeightedNoise c mode ε h X 0+heatWeightedNoise c mode ε h X (π/2)) := by
  let G (ζ : Space d) := ENNReal.ofReal (heatMultiplier h ζ)
  let F (a : ℝ) (ζ : Space d) := frequencyMax c mode ε X ζ a
  have hF (a : ℝ) : Measurable (F a) :=
    measurable_frequency_sup (A := Space d) (X := fun _ => X) (ζ := id) (a := fun _ => a)
      hd hN (t.prop.1.trans t.prop.2) hχ hε c mode (fun i => measurable_const (a := X i)) measurable_id measurable_const
  have hG : Measurable G := by dsimp [G,heatMultiplier]; fun_prop
  have hinv : 0 ≤ inversionConstant d := by unfold inversionConstant; positivity
  let obs ζ := heatMultiplier h ζ*dampedPhase c mode ε X ζ (-(inner ℝ x ζ)) t
  have hobs (ζ : Space d) : ‖obs ζ‖ₑ ≤ 2*(G ζ*F 0 ζ+G ζ*F (π/2) ζ) := by
    have hpos : 0 ≤ heatMultiplier h ζ := (exp_pos _).le
    rw [Real.eNorm_eq_ofReal_abs]
    change ENNReal.ofReal |heatMultiplier h ζ*dampedPhase c mode ε X ζ (-(inner ℝ x ζ)) t| ≤ _
    rw [abs_mul,abs_of_nonneg hpos,ENNReal.ofReal_mul hpos]
    refine (mul_le_mul_right (dampedPhase_any_offset_le hd hN hχ hε c mode X ζ _ t) (G ζ)).trans_eq ?_
    ring
  have hint := (eNorm_integral_le_lintegral_eNorm (μ := volume) obs).trans (lintegral_mono hobs)
  have h₀ : Measurable (fun ζ => G ζ*F 0 ζ) := hG.mul (hF 0)
  have htotal : Measurable (fun ζ => G ζ*F 0 ζ+G ζ*F (π/2) ζ) := h₀.add (hG.mul (hF (π/2)))
  rw [lintegral_const_mul _ htotal, lintegral_add_left h₀, Real.eNorm_eq_ofReal_abs] at hint
  rw [spatialNoise,abs_mul,abs_of_nonneg hinv,ENNReal.ofReal_mul hinv,mul_assoc]
  exact mul_le_mul_right hint _

end ParabolicKS
