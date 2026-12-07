module

public import ParabolicKS.SpatialNoise
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section
open Real MeasureTheory Set

namespace ParabolicKS

theorem measurable_dampedPhase_frequency {d N T χ R ε} (c : Continuum d T χ R) (mode : Convention)
    (X : Fin N → Path d T) (a : ℝ) (t : Time T) :
    Measurable (fun ζ => dampedPhase c mode ε X ζ a t) := by
  have hT := t.prop.1.trans t.prop.2
  have hp (i : Fin N) : Measurable (fun q : Space d × ℝ => phaseAt a q.1 (X i) q.2) := by
    have H := measurable_atTime (X i)
    unfold phaseAt; fun_prop
  have hc (r : ℝ) : Measurable (fun ζ => empiricalCos X ζ a r) := measurable_const.mul
    (Finset.measurable_fun_sum _ (fun i _ => ((hp i).comp (measurable_id.prodMk measurable_const)).cos))
  have hb (i : Fin N) : Measurable (fun q : Space d × ℝ => inner ℝ q.1 (driftAlong c mode ε X i q.2)) := by
    have hm := measurable_driftAlong_family c hT mode ε (X := fun _ : Space d × ℝ => X) (fun _ => measurable_const) i measurable_snd
    exact (show Continuous (fun q : Space d × Space d => inner ℝ q.1 q.2) by fun_prop).measurable.comp (measurable_fst.prodMk hm)
  have hB : Measurable (fun q : Space d × ℝ => empiricalSineDrift c mode ε X q.1 a q.2) :=
    measurable_const.mul (Finset.measurable_fun_sum _ (fun i _ => (hp i).sin.mul (hb i)))
  have hw : Measurable (fun q : Space d × ℝ => dampingWeight (‖q.1‖^2) t.val q.2) := by unfold dampingWeight; fun_prop
  exact ((hc _).sub ((hw.comp (measurable_id.prodMk measurable_const)).mul (hc _))).add
    (measurable_primitive_family (hw.mul hB) (measurable_const (a := t.val)) (fun _ => t.prop.1))

theorem continuous_dampedPhase {d N T χ R ε} (hd : 2≤d) (hN : 2≤N) (hT : 0≤T) (hχ : 0≤χ) (hε : 0<ε)
    (c : Continuum d T χ R) (mode : Convention) (X : Fin N → Path d T) (ζ : Space d) (a : ℝ) :
    Continuous (dampedPhase c mode ε X ζ a) := by
  let b := ‖ζ‖^2
  let B := empiricalSineDrift c mode ε X ζ a
  let F (r : ℝ) := exp (r*b)*B r
  have hI : IntervalIntegrable F volume 0 T := (intervalIntegrable_empiricalSineDrift hd hN hχ hε c mode X ζ a ⟨T,hT,le_rfl⟩).continuousOn_mul
    (show Continuous (fun r : ℝ => exp (r*b)) by fun_prop).continuousOn
  have hC := intervalIntegral.continuousOn_primitive_interval' hI (left_mem_uIcc : (0:ℝ)∈uIcc 0 T)
  rw [uIcc_of_le hT] at hC
  have h₁ := continuousOn_iff_continuous_domRestrict.mp (continuousOn_empiricalCos X ζ a)
  have h₂ : Continuous (fun t : Time T => exp (-t.val*b)) := by fun_prop
  have he (t : Time T) (r : ℝ) : dampingWeight b t.val r=exp (-t.val*b)*exp (r*b) := by
    rw [dampingWeight,← exp_add]; congr 1; ring
  have hform (t : Time T) : dampedPhase c mode ε X ζ a t =
      empiricalCos X ζ a t.val-exp (-t.val*b)*empiricalCos X ζ a 0 +
      exp (-t.val*b)*(∫ r in (0:ℝ)..t.val,F r) := by
    unfold dampedPhase
    simp only [← show b=‖ζ‖^2 from rfl,he,zero_mul,exp_zero,mul_one,mul_assoc,F,B,intervalIntegral.integral_const_mul]
  rw [funext hform]
  exact (h₁.sub (h₂.mul_const _)).add (h₂.mul (continuousOn_iff_continuous_domRestrict.mp hC))

theorem dampedPhase_gaussian_majorant {d N T χ R ε h} (hd : 2≤d) (hN : 2≤N) (hT : 0≤T)
    (hχ : 0≤χ) (hε : 0<ε) (hh : 0<h) (c : Continuum d T χ R) (mode : Convention) (X : Fin N → Path d T) :
    ∃ G : Space d → ℝ, Integrable G ∧ ∀ ζ a (t : Time T), |heatMultiplier h ζ*dampedPhase c mode ε X ζ a t| ≤ G ζ := by
  obtain ⟨B,_,hB,_,HB⟩ := particleDrift_bounds hd hN hT hχ hε c
  let G (ζ : Space d) := 2*heatMultiplier h ζ + (T*B)*(heatMultiplier h ζ*‖ζ‖)
  refine ⟨G,((integrable_heatMultiplier d hh).const_mul 2).add ((heatMultiplier_first_moment (d := d) hh).1.const_mul (T*B)),?_⟩
  intro ζ a t
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have havg (F : Fin N → ℝ) (v : ℝ) (hf : ∀ i,|F i|≤v) : |(N:ℝ)⁻¹*∑ i,F i|≤v := by
    have H := (Finset.abs_sum_le_sum_abs F Finset.univ).trans (Finset.sum_le_sum (fun i _ => hf i))
    simpa [abs_mul,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel_left₀ hn.ne'] using mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hn.le)
  have hcos (r : ℝ) : |empiricalCos X ζ a r|≤1 := havg _ _ (fun i => abs_cos_le_one _)
  have hw (r : ℝ) (hr : r≤t.val) : |dampingWeight (‖ζ‖^2) t.val r|≤1 := by
    rw [dampingWeight,abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) (sq_nonneg _))
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖ζ‖*B)
    (f := fun r => dampingWeight (‖ζ‖^2) t.val r*empiricalSineDrift c mode ε X ζ a r) (a := 0) (b := t.val) (by
      intro r hr
      rw [uIoc_of_le t.prop.1] at hr
      rw [Real.norm_eq_abs,abs_mul]
      apply (mul_le_of_le_one_left (abs_nonneg _) (hw _ hr.2)).trans
      apply havg
      intro i
      rw [abs_mul]
      apply (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (HB mode X X i r ⟨hr.1.le,hr.2.trans t.prop.2⟩).1 (norm_nonneg _)))
  simp only [Real.norm_eq_abs,sub_zero,abs_of_nonneg t.prop.1] at hint
  have h0 := mul_le_mul (hw 0 t.prop.1) (hcos 0) (abs_nonneg _) zero_le_one
  have he : |dampedPhase c mode ε X ζ a t|≤2+T*(‖ζ‖*B) := by
    unfold dampedPhase
    apply (abs_add_le ..).trans
    have h₁ := abs_sub (empiricalCos X ζ a t.val) (dampingWeight (‖ζ‖^2) t.val 0*empiricalCos X ζ a 0)
    rw [abs_mul] at h₁
    nlinarith [hcos t.val,mul_le_mul_of_nonneg_right t.prop.2 (mul_nonneg (norm_nonneg ζ) hB)]
  rw [abs_mul,abs_of_pos (show 0<heatMultiplier h ζ from exp_pos _)]
  exact (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans_eq (by dsimp only [G,heatMultiplier]; ring)

end ParabolicKS
