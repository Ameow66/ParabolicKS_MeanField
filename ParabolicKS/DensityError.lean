module

public import ParabolicKS.ContinuumTime

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology

namespace ParabolicKS

def densityError {d N T χ R} (c : Continuum d T χ R) (h : ℝ) (X : Fin N → Path d T) (r : ℝ) :=
  ⨆ x, |smoothedCloud h X r x-evolve h (c.density r) x|

theorem cloud_bounds {d N T} (hN : 0 < N) {h : ℝ} (hh : 0 < h) (X : Fin N → Path d T)
    (r : ℝ) (x : Space d) :
    0 ≤ smoothedCloud h X r x ∧ smoothedCloud h X r x ≤ (4*π*h)^(-(d:ℝ)/2) := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  unfold smoothedCloud
  constructor
  · exact mul_nonneg (inv_nonneg.mpr hn.le) (Finset.sum_nonneg fun i _ => (heat_pos d hh _).le)
  · apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin N) _ =>
      heat_sup_bound hh (x-atTime (X i) r))) (inv_nonneg.mpr hn.le)).trans_eq
    simp [hn.ne',mul_assoc]

theorem densityError_spec {d N T χ R} (c : Continuum d T χ R) (hN : 0 < N) {h : ℝ} (hh : 0 < h)
    (X : Fin N → Path d T) {r : ℝ} (hr : r ∈ Icc 0 T) :
    (∀ x, |smoothedCloud h X r x-evolve h (c.density r) x| ≤ densityError c h X r) ∧
      0 ≤ densityError c h X r ∧ densityError c h X r ≤ (4*π*h)^(-(d:ℝ)/2)+R := by
  let F (x : Space d) := |smoothedCloud h X r x-evolve h (c.density r) x|
  have hpt (x : Space d) : F x ≤ (4*π*h)^(-(d:ℝ)/2)+R := by
    have hq := cloud_bounds hN hh X r x
    have hv := smoothed_density_bound c hr hh x
    rw [smoothMeasure_density c hr hh.ne'] at hv
    exact (abs_sub _ _).trans (by simpa only [abs_of_nonneg hq.1,abs_of_nonneg hv.1] using add_le_add hq.2 hv.2)
  have hb : BddAbove (range F) := ⟨_,forall_mem_range.2 hpt⟩
  have hl (x : Space d) : F x ≤ densityError c h X r := le_ciSup hb x
  exact ⟨hl, (abs_nonneg _).trans (hl 0),ciSup_le hpt⟩

theorem cloud_time_bound {d N T} {h : ℝ} (hh : 0 < h) (X : Fin N → Path d T) (s t : Time T) (x : Space d) :
    |smoothedCloud h X t.val x-smoothedCloud h X s.val x| ≤
      (N:ℝ)⁻¹*∑ i, heatSpatialSlope d h*‖X i t-X i s‖ := by
  unfold smoothedCloud
  rw [← mul_sub, ← Finset.sum_sub_distrib,abs_mul,abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 (Nat.cast_nonneg _))
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro i _
  simp only [atTime,dite_eq_left t.prop,dite_eq_left s.prop]
  have he : (x-X i t)-(x-X i s)=X i s-X i t := by abel
  simpa only [he,norm_sub_rev (X i s) (X i t)] using heat_lipschitz_uniform hh le_rfl (x-X i t) (x-X i s)

theorem continuous_densityError {d N T χ R} (c : Continuum d T χ R) (hN : 0 < N) {h : ℝ} (hh : 0 < h)
    (X : Fin N → Path d T) : Continuous (fun t : Time T => densityError c h X t.val) := by
  let D (t : Time T) := densityError c h X t.val
  let F (t : Time T) (x : Space d) := smoothedCloud h X t.val x-evolve h (c.density t.val) x
  let A := (heatSpatialSlope d h+T*gradHeatSpatialSlope d h*R)*commutatorConstant d
  let B := heatSpatialSlope d h*R
  let W (s t : Time T) := (N:ℝ)⁻¹*(∑ i, heatSpatialSlope d h*‖X i t-X i s‖) +
    (A*sqrt |t.val-s.val| + |t.val-s.val| * B)
  have hρ (s t : Time T) (x : Space d) :
      |evolve h (c.density t.val) x-evolve h (c.density s.val) x| ≤ A*sqrt |t.val-s.val| + |t.val-s.val| * B := by
    rcases le_total s.val t.val with hst|hts
    · simpa only [abs_of_nonneg (sub_nonneg.mpr hst),A,B] using smooth_density_time_increment c hh s t hst x
    · rw [abs_sub_comm,abs_sub_comm t.val s.val,abs_of_nonneg (sub_nonneg.mpr hts)]
      exact smooth_density_time_increment c hh t s hts x
  have hpt (s t : Time T) (x : Space d) : |F t x-F s x| ≤ W s t := by
    change |(_-_)-(_-_)| ≤ _
    rw [show (smoothedCloud h X t.val x-evolve h (c.density t.val) x)-
      (smoothedCloud h X s.val x-evolve h (c.density s.val) x) =
      (smoothedCloud h X t.val x-smoothedCloud h X s.val x)-(evolve h (c.density t.val) x-evolve h (c.density s.val) x) by ring]
    exact (abs_sub _ _).trans (add_le_add (cloud_time_bound hh X s t x) (hρ s t x))
  have hs (s t : Time T) : D t ≤ D s+W s t := by
    apply ciSup_le
    intro x
    have h₀ := (densityError_spec c hN hh X s.prop).1 x
    change |F t x| ≤ _
    calc
      _ = |F t x-F s x+F s x| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le ..).trans (by linarith [hpt s t x,show |F s x| ≤ D s from h₀])
  have he (s t : Time T) : W t s = W s t := by simp only [W,norm_sub_rev (X _ s) (X _ t),abs_sub_comm s.val t.val]
  have hab (s t : Time T) : |D t-D s| ≤ W s t := by
    rw [abs_le]
    have h₀ := hs t s
    rw [he s t] at h₀
    constructor <;> linarith [hs s t]
  apply continuous_iff_continuousAt.2
  intro s
  apply Metric.tendsto_nhds.2
  intro e hepos
  have hc : Continuous (fun t => W s t) := by
    dsimp [W]; fun_prop
  have wh : W s s = 0 := by simp [W]
  filter_upwards [hc.continuousAt.eventually_lt_const (wh ▸ hepos)] with t ht
  exact (hab s t).trans_lt ht

end ParabolicKS
