module

public import ParabolicKS.HeatBounds
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section
noncomputable section
open MeasureTheory Real Set

namespace ParabolicKS

theorem drift_zero_eq {d T χ R} (c : Continuum d T χ R) (hT : 0 ≤ T) (x : Space d) :
    c.drift 0 x = χ • c.initialGradient x := by
  simpa [initialDrift,evolve] using c.history 0 ⟨le_rfl,hT⟩ x

private theorem initialDrift_as_average {d T χ R} (c : Continuum d T χ R) (hT : 0 ≤ T)
    {t : ℝ} (ht : t ≠ 0) (x : Space d) :
    initialDrift χ c.decay c.initialGradient t x =
      exp (-c.decay*t) • ∫ y, heat d t y • c.drift 0 (x-y) := by
  have h := integral_sub_left_eq_self (fun y => heat d t y • c.drift 0 (x-y)) volume x
  simp only [sub_sub_cancel] at h
  rw [← h]
  simp_rw [drift_zero_eq c hT, smul_comm (heat d t _) χ]
  rw [integral_smul]
  simp [initialDrift,evolve,ht,smul_smul,mul_comm]

/-- The initial part of the drift inherits both of its uniform bounds directly
from the regularity budget at time zero. -/
theorem initialDrift_bounds {d T χ R} (c : Continuum d T χ R) (hT : 0 ≤ T)
    {t : ℝ} (ht : 0 ≤ t) :
    (∀ x, ‖initialDrift χ c.decay c.initialGradient t x‖ ≤ R) ∧
      ∀ x y, ‖initialDrift χ c.decay c.initialGradient t x -
        initialDrift χ c.decay c.initialGradient t y‖ ≤ R*‖x-y‖ := by
  obtain ⟨a,b,L,ha,hb,hL,hbudget,_,hsize,hslope⟩ := c.regular 0 ⟨le_rfl,hT⟩
  have hsize' (x : Space d) := (hsize x).trans (show b ≤ R by linarith)
  have hslope' (x y : Space d) := (hslope x y).trans
    (mul_le_mul_of_nonneg_right (show L ≤ R by linarith) (norm_nonneg _))
  rcases ht.eq_or_lt with rfl | ht
  · simp only [initialDrift,evolve,ite_true,mul_zero,exp_zero,mul_one]
    simpa only [drift_zero_eq c hT] using And.intro hsize' hslope'
  have hh (z : Space d) := (heat_pos d ht z).le
  have hdamp : exp (-c.decay*t) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [c.decay_nonneg])
  have hm : Measurable (c.drift 0) := c.drift_meas.comp (measurable_const.prodMk measurable_id)
  have hint (x : Space d) : Integrable (fun z => heat d t z • c.drift 0 (x-z)) := by
    apply ((integrable_heat d ht).mul_const R).mono'
    · apply Measurable.aestronglyMeasurable
      exact (show Measurable (heat d t) by unfold heat; fun_prop).smul
        (hm.comp (measurable_const.sub measurable_id))
    · exact ae_of_all _ fun z => by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hh z)]
        exact mul_le_mul_of_nonneg_left (hsize' _) (hh z)
  constructor
  · intro x
    rw [initialDrift_as_average c hT ht.ne',norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    refine (mul_le_of_le_one_left (norm_nonneg _) hdamp).trans ?_
    calc
      _ ≤ ∫ z, heat d t z * R := by
        apply norm_integral_le_of_norm_le ((integrable_heat d ht).mul_const R)
        exact ae_of_all _ fun z => by
          rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hh z)]
          exact mul_le_mul_of_nonneg_left (hsize' _) (hh z)
      _ = R := by rw [integral_mul_const,integral_heat d ht,one_mul]
  · intro x y
    rw [initialDrift_as_average c hT ht.ne',initialDrift_as_average c hT ht.ne',
      ← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _), ← integral_sub (hint x) (hint y)]
    refine (mul_le_of_le_one_left (norm_nonneg _) hdamp).trans ?_
    calc
      _ ≤ ∫ z, heat d t z*(R*‖x-y‖) := by
        apply norm_integral_le_of_norm_le ((integrable_heat d ht).mul_const _)
        exact ae_of_all _ fun z => by
          rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hh z)]
          simpa only [sub_sub_sub_cancel_right] using
            mul_le_mul_of_nonneg_left (hslope' (x-z) (y-z)) (hh z)
      _ = _ := by rw [integral_mul_const,integral_heat d ht,one_mul]

theorem measurable_initialDrift {d T χ R} (c : Continuum d T χ R) (hT : 0 ≤ T) :
    Measurable (Function.uncurry (initialDrift χ c.decay c.initialGradient)) := by
  let F (qy : (ℝ × Space d) × Space d) :=
    heat d qy.1.1 qy.2 • c.drift 0 (qy.1.2-qy.2)
  have hm : Measurable (c.drift 0) := c.drift_meas.comp (measurable_const.prodMk measurable_id)
  have hf : Measurable F := by dsimp [F,heat]; fun_prop
  have hi := (hf.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hg : Measurable (fun q : ℝ × Space d => if q.1 = 0 then c.drift 0 q.2
      else exp (-c.decay*q.1) • ∫ y, F (q,y)) := by
    apply Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) (hm.comp measurable_snd)
    exact (by fun_prop : Measurable (fun q : ℝ × Space d => exp (-c.decay*q.1))).smul hi
  have heq : Function.uncurry (initialDrift χ c.decay c.initialGradient) =
      fun q : ℝ × Space d => if q.1 = 0 then c.drift 0 q.2
        else exp (-c.decay*q.1) • ∫ y, F (q,y) := by
    funext ⟨t,x⟩
    by_cases ht : t = 0
    · subst t
      simp [Function.uncurry,initialDrift,evolve,drift_zero_eq c hT]
    · simp [Function.uncurry,ht,F,initialDrift_as_average c hT ht]
  exact heq ▸ hg

end ParabolicKS
