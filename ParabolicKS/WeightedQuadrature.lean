module

public import ParabolicKS.UniformMesh
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology

namespace ParabolicKS

/-- Left samples of a continuous phase may multiply an arbitrary bounded measurable
drift. Only the phase is frozen on a cell. The drift is integrated exactly. -/
theorem weighted_quadrature_bound {T : ℝ} (t : Time T) {n k : ℕ} (hk : k ≤ n)
    {φ b : ℝ → ℝ} {B η : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η) (hb : ∀ r ∈ Icc 0 T, |b r| ≤ B)
    (hI : IntegrableOn b (Icc 0 T)) (hJ : IntegrableOn (fun r => φ r*b r) (Icc 0 T))
    (hmod : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, |x-y| ≤ t.val/n → |φ x-φ y| ≤ η) :
    let u := fun l => (uniformNode t n l).val
    |(∑ l ∈ Finset.range k, φ (u l)*(∫ r in u l..u (l+1), b r)) -
      ∫ r in (0:ℝ)..u k, φ r*b r| ≤ η*B*t.val := by
  let u := fun l => (uniformNode t n l).val
  have hu (l : ℕ) : u l ∈ Icc 0 T := (uniformNode t n l).prop
  have hm (l : ℕ) : u l ≤ u (l+1) := uniformNode_monotone t n (Nat.le_succ l)
  have hIcell {F : ℝ → ℝ} (hF : IntegrableOn F (Icc 0 T)) (l : ℕ) :
      IntervalIntegrable F volume (u l) (u (l+1)) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hm l)]
    exact hF.mono_set (fun r hr => ⟨(hu _).1.trans hr.1.le,hr.2.trans (hu _).2⟩)
  have he (l : ℕ) (hl : l < k) :
      |φ (u l)*(∫ r in u l..u (l+1), b r) - ∫ r in u l..u (l+1), φ r*b r| ≤ η*B*(t.val/n) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      ((hIcell hI l).const_mul _) (hIcell hJ l)]
    have hpt (r : ℝ) (hr : r ∈ uIoc (u l) (u (l+1))) :
        ‖φ (u l)*b r-φ r*b r‖ ≤ η*B := by
      rw [uIoc_of_le (hm l)] at hr
      have hr' : r ∈ Icc 0 T := ⟨(hu _).1.trans hr.1.le,hr.2.trans (hu _).2⟩
      have hdist : |u l-r| ≤ t.val/n := by
        rw [abs_of_nonpos (sub_nonpos.mpr hr.1.le),neg_sub,← uniformNode_step t (hl.trans_le hk)]
        exact sub_le_sub_right hr.2 _
      rw [← sub_mul,Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (hmod _ (hu l) _ hr' hdist) (hb r hr') (abs_nonneg _) hη
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hm l)),
      show u (l+1)-u l = t.val/n from uniformNode_step t (hl.trans_le hk),
      abs_of_nonneg (div_nonneg t.prop.1 (Nat.cast_nonneg n))] using h
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := u) (n := k)
    (fun l _ => hIcell hJ l)
  rw [show u 0 = 0 from uniformNode_zero t n] at hsum
  change |(∑ l ∈ Finset.range k, φ (u l)*(∫ r in u l..u (l+1), b r)) - _| ≤ _
  rw [← hsum,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ l ∈ Finset.range k, |φ (u l)*(∫ r in u l..u (l+1), b r) - ∫ r in u l..u (l+1), φ r*b r| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l ∈ Finset.range k, η*B*(t.val/n) := Finset.sum_le_sum (fun l hl => he l (Finset.mem_range.mp hl))
    _ = (k:ℝ)*(η*B*(t.val/n)) := by simp
    _ ≤ (n:ℝ)*(η*B*(t.val/n)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity [t.prop.1])
    _ ≤ η*B*t.val := by
      by_cases hn : n = 0
      · simp [hn]; positivity [t.prop.1]
      · apply le_of_eq; field_simp

/-- This convergence is uniform in the chosen last grid index. -/
theorem weighted_quadrature_tendsto {T : ℝ} (t : Time T) (cells k : ℕ → ℕ)
    (hcells : Tendsto cells atTop atTop) (hk : ∀ n, k n ≤ cells n)
    {φ b : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 T)) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ r ∈ Icc 0 T, |b r| ≤ B) (hI : IntegrableOn b (Icc 0 T))
    (hJ : IntegrableOn (fun r => φ r*b r) (Icc 0 T)) :
    Tendsto (fun n =>
      let u := fun l => (uniformNode t (cells n) l).val
      (∑ l ∈ Finset.range (k n), φ (u l)*(∫ r in u l..u (l+1), b r)) -
        ∫ r in (0:ℝ)..u (k n), φ r*b r) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  let η := e/(B*t.val+1)
  have hBt : 0 ≤ B*t.val := mul_nonneg hB t.prop.1
  have hη : 0 < η := div_pos he (by linarith)
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hφ) η hη
  have hh : Tendsto (fun n : ℕ => t.val/n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  filter_upwards [(hh.comp hcells).eventually_lt_const hδ] with n hn
  rw [Real.dist_eq,sub_zero]
  refine (weighted_quadrature_bound t (hk n) hB hη.le hb hI hJ ?_).trans_lt ?_
  · intro x hx y hy hxy
    exact (hmod x hx y hy (hxy.trans_lt hn)).le
  · dsimp [η]
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_lt_iff₀ (by linarith)]
    nlinarith

end ParabolicKS
