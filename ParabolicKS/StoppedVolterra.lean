module

public import ParabolicKS.AbelKernel

@[expose] public section
noncomputable section
open Real MeasureTheory Set

namespace ParabolicKS

def volterraHalf (f : ℝ → ℝ) (t : ℝ) := ∫ r in (0:ℝ)..t, halfKernel (t-r)*f r

theorem exists_halfKernel_weight (C : ℝ) :
    ∃ a : ℝ, 0 < a ∧ sqrt (1/a)*Gamma (1/2) ≤ 1 ∧ C^2*(sqrt (1/a)*Gamma (1/2)) ≤ 1/8 := by
  let g := Gamma (1/2)
  let b := 8*(1+C^2)*(1+g)
  have hg : 0 < g := Gamma_pos_of_pos (by norm_num)
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨b^2,sq_pos_of_pos hb,?_⟩
  rw [one_div,sqrt_inv,sqrt_sq hb.le]
  have h₁ : g ≤ b := by dsimp [b]; nlinarith [sq_nonneg C,mul_nonneg (sq_nonneg C) hg.le]
  have h₂ : 8*(C^2*g) ≤ b := by dsimp [b]; nlinarith [sq_nonneg C]
  constructor
  · change b⁻¹*g ≤ 1; simpa only [inv_mul_eq_div,div_le_one hb] using h₁
  · change C^2*(b⁻¹*g) ≤ 1/8
    rw [show C^2*(b⁻¹*g)=(C^2*g)/b by ring,div_le_iff₀ hb]; linarith

/-- First crossing of a deterministic exponential barrier. Only the time supremum of
the density enters the stopping condition. The flux and both convolutions are the
ones supplied by the preceding field and comparison estimates. -/
theorem stopped_volterra_control {T C a A : ℝ} (hC : 0 ≤ C) (ha : 0 < a)
    (hk : sqrt (1/a)*Gamma (1/2) ≤ 1) (hsmall : C^2*(sqrt (1/a)*Gamma (1/2)) ≤ 1/8)
    (hA : 0 < A) (hgood : 4*A*exp (a*T) ≤ 1) {D B : ℝ → ℝ}
    (hc : ContinuousOn D (Icc 0 T))
    (hI : ∀ t ∈ Icc 0 T, IntervalIntegrable (fun r => halfKernel (t-r)*D r) volume 0 t)
    (hJ : ∀ t ∈ Icc 0 T, IntervalIntegrable (fun r => halfKernel (t-r)*B r) volume 0 t)
    (hfield : ∀ s ∈ Icc 0 T, D s ≤ 1 → B s ≤ C*(A+D s+volterraHalf D s))
    (hdens : ∀ s ∈ Icc 0 T, D s ≤ A+C*volterraHalf B s) :
    (∀ s ∈ Icc 0 T, D s < 4*A*exp (a*s)) ∧
      ∀ s ∈ Icc 0 T, B s ≤ 9*C*A*exp (a*s) := by
  let k := sqrt (1/a)*Gamma (1/2)
  have hk₀ : 0 ≤ k := mul_nonneg (sqrt_nonneg _) (Gamma_nonneg_of_nonneg (by norm_num))
  have hu (s : ℝ) (hs : s ∈ Icc 0 T) (hb : ∀ r ∈ Ioo 0 s, D r ≤ 4*A*exp (a*r)) :
      volterraHalf D s ≤ 4*A*exp (a*s) := by
    have H := halfKernel_weighted_estimate ha hs.1 (by positivity : 0 ≤ 4*A) (hI s hs) hb
    change exp (-(a*s))*volterraHalf D s ≤ 4*A*k at H
    rw [exp_neg,inv_mul_eq_div,div_le_iff₀ (exp_pos _)] at H
    calc
      _ ≤ _ := H
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity : 0 ≤ 4*A) hk) (exp_pos _).le
  have hboundB (s : ℝ) (hs : s ∈ Icc 0 T) (hds : D s ≤ 4*A*exp (a*s))
      (hpast : ∀ r ∈ Ioo 0 s, D r ≤ 4*A*exp (a*r)) : B s ≤ 9*C*A*exp (a*s) := by
    have hem : 1 ≤ exp (a*s) := one_le_exp (mul_nonneg ha.le hs.1)
    have heT : exp (a*s) ≤ exp (a*T) := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 ha.le)
    have h₁ : D s ≤ 1 := hds.trans ((mul_le_mul_of_nonneg_left heT (by positivity : 0 ≤ 4*A)).trans hgood)
    calc
      _ ≤ _ := hfield s hs h₁
      _ ≤ C*(A*exp (a*s)+4*A*exp (a*s)+4*A*exp (a*s)) := by
        apply mul_le_mul_of_nonneg_left _ hC
        exact add_le_add (add_le_add (le_mul_of_one_le_right hA.le hem) hds) (hu s hs hpast)
      _ = _ := by ring
  have hbar : ∀ s ∈ Icc 0 T, D s < 4*A*exp (a*s) := by
    by_contra! hbad
    let bad := {s : Time T | 4*A*exp (a*s.val) ≤ D s.val}
    have hcl : IsClosed bad := isClosed_le (by fun_prop) (continuousOn_iff_continuous_domRestrict.mp hc)
    obtain ⟨s,hs,hmin⟩ := hcl.isCompact.exists_isLeast (by
      obtain ⟨r,hr,h⟩ := hbad; exact ⟨⟨r,hr⟩,h⟩)
    have hbefore {r : ℝ} (hr : 0 ≤ r) (hrs : r < s.val) : D r ≤ 4*A*exp (a*r) := by
      let r' : Time T := ⟨r,hr,hrs.le.trans s.prop.2⟩
      have hnot : r' ∉ bad := fun h => (not_le_of_gt hrs) (hmin h)
      exact (lt_of_not_ge hnot).le
    have hB (r : ℝ) (hr : r ∈ Ioo 0 s.val) : B r ≤ 9*C*A*exp (a*r) :=
      hboundB r ⟨hr.1.le,hr.2.le.trans s.prop.2⟩ (hbefore hr.1.le hr.2)
        (fun y hy => hbefore hy.1.le (hy.2.trans hr.2))
    have H := halfKernel_weighted_estimate ha s.prop.1 (by positivity : 0 ≤ 9*C*A)
      (hJ _ s.prop) hB
    change exp (-(a*s.val))*volterraHalf B s.val ≤ 9*C*A*k at H
    rw [exp_neg,inv_mul_eq_div,div_le_iff₀ (exp_pos _)] at H
    have hsl : 9*C^2*k ≤ 9/8 := by linarith
    have h₁ := mul_le_mul_of_nonneg_right hsl (mul_nonneg hA.le (exp_pos (a*s.val)).le)
    have h₂ := mul_le_mul_of_nonneg_left H hC
    have h₃ := le_mul_of_one_le_right hA.le (one_le_exp (mul_nonneg ha.le s.prop.1))
    change 4*A*exp (a*s.val) ≤ D s.val at hs
    nlinarith [hdens s.val s.prop,mul_pos hA (exp_pos (a*s.val))]
  refine ⟨hbar,fun s hs => hboundB s hs (hbar s hs).le (fun r hr => (hbar r ⟨hr.1.le,hr.2.le.trans hs.2⟩).le)⟩

end ParabolicKS
