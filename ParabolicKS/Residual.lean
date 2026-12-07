module

public import ParabolicKS.CutoffDrift
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology

namespace ParabolicKS

def driftAlong {d N T χ R S} (c : Continuum d T χ R) (mode : Convention) (ε : ℝ)
    (X : Fin N → Path d S) (i : Fin N) (t : ℝ) :=
  particleDrift c mode ε X i t (atTime (X i) t)

/-- Subtracting the integrated drift recovers the additive driver on any time prefix. -/
def residual {d N T χ R S} (c : Continuum d T χ R) (mode : Convention) (ε : ℝ)
    (X : Fin N → Path d S) (i : Fin N) (t : Time S) :=
  X i t - ∫ r in (0:ℝ)..t.val, driftAlong c mode ε X i r

theorem integrableOn_driftAlong {d N T χ R S ε} (hd : 2 ≤ d) (hN : 2 ≤ N)
    (hT : 0 ≤ T) (hχ : 0 ≤ χ) (hε : 0 < ε) (c : Continuum d T χ R)
    (mode : Convention) (X : Fin N → Path d S) (i : Fin N) :
    IntegrableOn (driftAlong c mode ε X i) (Icc 0 S) := by
  obtain ⟨B,_,_,_,h⟩ := particleDrift_bounds hd hN hT hχ hε c
  have hm := (measurable_particleDrift c hT mode ε X i).comp
    (measurable_id.prodMk (measurable_atTime (X i)))
  exact (integrableOn_const measure_Icc_lt_top.ne (C := B)).mono' hm.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun r hr => (h mode X X i r hr).1))

theorem continuous_residual_time {d N T χ R S ε} (hd : 2 ≤ d) (hN : 2 ≤ N)
    (hT : 0 ≤ T) (hχ : 0 ≤ χ) (hε : 0 < ε) (hS : 0 ≤ S) (c : Continuum d T χ R)
    (mode : Convention) (X : Fin N → Path d S) (i : Fin N) :
    Continuous (residual c mode ε X i) := by
  have hI := integrableOn_driftAlong hd hN hT hχ hε c mode X i
  rw [← uIcc_of_le hS] at hI
  have hf := intervalIntegral.continuousOn_primitive_interval hI
  rw [uIcc_of_le hS] at hf
  exact (X i).continuous.sub (continuousOn_iff_continuous_domRestrict.mp hf)

private theorem intervalIntegrable_driftAlong {d N T χ R S ε} (hd : 2 ≤ d) (hN : 2 ≤ N)
    (hT : 0 ≤ T) (hχ : 0 ≤ χ) (hε : 0 < ε) (c : Continuum d T χ R)
    (mode : Convention) (X : Fin N → Path d S) (i : Fin N) (t : Time S) :
    IntervalIntegrable (driftAlong c mode ε X i) volume 0 t.val := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t.prop.1]
  exact (integrableOn_driftAlong hd hN hT hχ hε c mode X i).mono_set
    (fun r hr => ⟨hr.1.le,hr.2.trans t.prop.2⟩)

private theorem path_distance_bound {d N S} (X Y : Fin N → Path d S) (i : Fin N) (t : Time S) :
    ‖X i t-Y i t‖ ≤ dist X Y := by
  rw [← dist_eq_norm]
  exact (ContinuousMap.dist_apply_le_dist (f := X i) (g := Y i) t).trans (dist_le_pi_dist X Y i)

theorem continuous_residual_path {d N T χ R S ε} (hd : 2 ≤ d) (hN : 2 ≤ N)
    (hT : 0 ≤ T) (hχ : 0 ≤ χ) (hε : 0 < ε) (c : Continuum d T χ R)
    (mode : Convention) (i : Fin N) (t : Time S) :
    Continuous (fun X => residual c mode ε X i t) := by
  obtain ⟨_,L,_,hL,h⟩ := particleDrift_bounds hd hN hT hχ hε c
  apply LipschitzWith.continuous (K := ⟨1+L*t.val,by positivity [t.prop.1]⟩)
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  have hs (r : ℝ) (hr : r ∈ Ioc 0 t.val) :
      ‖driftAlong c mode ε X i r-driftAlong c mode ε Y i r‖ ≤ L*dist X Y := by
    apply (h mode X Y i r ⟨hr.1.le,hr.2.trans t.prop.2⟩).2 _ dist_nonneg
    intro j s hs
    have hs' : s ∈ Icc 0 S := ⟨hs.1,hs.2.trans (hr.2.trans t.prop.2)⟩
    simpa [atTime,hs'] using path_distance_bound X Y j ⟨s,hs'⟩
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := t.val) (C := L*dist X Y) (fun r hr => hs r (by
      rwa [uIoc_of_le t.prop.1] at hr))
  rw [sub_zero,abs_of_nonneg t.prop.1] at hi
  rw [dist_eq_norm]
  unfold residual
  rw [sub_sub_sub_comm,← intervalIntegral.integral_sub
    (intervalIntegrable_driftAlong hd hN hT hχ hε c mode X i t)
    (intervalIntegrable_driftAlong hd hN hT hχ hε c mode Y i t)]
  exact (norm_sub_le _ _).trans ((add_le_add (path_distance_bound X Y i t) hi).trans_eq (by
    change dist X Y+(L*dist X Y)*t.val = (1+L*t.val)*dist X Y
    ring))

private theorem weighted_time_integral {t L : ℝ} (hL : 0 ≤ L) :
    L * (∫ v in (0:ℝ)..t, exp ((2*L+1)*v)) ≤ exp ((2*L+1)*t)/2 := by
  have hc : 0 < 2*L+1 := by linarith
  rw [intervalIntegral.integral_comp_mul_left exp hc.ne',mul_zero,integral_exp,exp_zero,smul_eq_mul]
  have h := mul_le_mul_of_nonneg_right (show L/(2*L+1) ≤ 1/2 by
    apply (div_le_iff₀ hc).2; linarith) (exp_pos ((2*L+1)*t)).le
  calc
    _ = L/(2*L+1)*(exp ((2*L+1)*t)-1) := by ring
    _ ≤ L/(2*L+1)*exp ((2*L+1)*t) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ _ := by linarith

/-- Pathwise uniqueness on a prefix. Agreement of the driving residual is sufficient. -/
theorem residual_injective {d N T χ R S ε} (hd : 2 ≤ d) (hN : 2 ≤ N)
    (hT : 0 ≤ T) (hχ : 0 ≤ χ) (hε : 0 < ε) (c : Continuum d T χ R)
    (mode : Convention) : Function.Injective (residual (N := N) (S := S) c mode ε) := by
  intro X Y hXY
  obtain ⟨_,L,_,hL,h⟩ := particleDrift_bounds hd hN hT hχ hε c
  let M := dist X Y
  have hM : 0 ≤ M := dist_nonneg
  let w (t : ℝ) := exp ((2*L+1)*t)
  have hw : Monotone w := fun s t hst => exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst (by positivity))
  have H (n : ℕ) : ∀ i (t : Time S), ‖X i t-Y i t‖ ≤ (M*(1/2:ℝ)^n)*w t.val := by
    induction n with
    | zero =>
      intro i t
      rw [pow_zero,mul_one]
      exact (path_distance_bound X Y i t).trans (le_mul_of_one_le_right hM
        (one_le_exp (mul_nonneg (by positivity) t.prop.1)))
    | succ n ih =>
      intro i t
      let A := M*(1/2:ℝ)^n
      have hA : 0 ≤ A := by dsimp [A]; positivity
      have hs (r : ℝ) (hr : r ∈ Ioc 0 t.val) :
          ‖driftAlong c mode ε X i r-driftAlong c mode ε Y i r‖ ≤ (A*L)*w r := by
        have hr' : r ∈ Icc 0 S := ⟨hr.1.le,hr.2.trans t.prop.2⟩
        have he (j : Fin N) (s : ℝ) (hs : s ∈ Icc 0 r) :
            ‖atTime (X j) s-atTime (Y j) s‖ ≤ A*w r := by
          have hmem : s ∈ Icc 0 S := ⟨hs.1,hs.2.trans hr'.2⟩
          simpa only [atTime,dite_eq_left hmem] using (ih j ⟨s,hmem⟩).trans
            (mul_le_mul_of_nonneg_left (hw hs.2) hA)
        exact ((h mode X Y i r hr').2 (A*w r) (mul_nonneg hA (exp_pos _).le) he).trans_eq (by ring)
      have hcont : Continuous w := by dsimp [w]; fun_prop
      have hi := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) t.prop.1 (ae_of_all _ hs)
        (hcont.intervalIntegrable _ _ |>.const_mul (A*L))
      rw [intervalIntegral.integral_const_mul,mul_assoc] at hi
      have he := congrFun (congrFun hXY i) t
      unfold residual at he
      have he' : X i t-Y i t = ∫ r in (0:ℝ)..t.val,
          driftAlong c mode ε X i r-driftAlong c mode ε Y i r := by
        rw [intervalIntegral.integral_sub (intervalIntegrable_driftAlong hd hN hT hχ hε c mode X i t)
          (intervalIntegrable_driftAlong hd hN hT hχ hε c mode Y i t)]
        abel_nf at he ⊢
        linear_combination (norm := abel) he
      rw [he']
      exact (hi.trans (mul_le_mul_of_nonneg_left (weighted_time_integral hL) hA)).trans_eq (by
        dsimp only [A,w]; rw [pow_succ]; ring)
  funext i
  ext1 t
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  have hz := (tendsto_const_nhds (x := M)).mul
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds (by simpa using hz.mul_const (w t.val))
    (fun n => H n i t)

end ParabolicKS
