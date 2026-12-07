module

public import ParabolicKS.Statement
public import ParabolicKS.Dynamics

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped NNReal

namespace ParabolicKS

/-- In the two-particle system, receiver 0 sees only source 1 at unit weight. -/
theorem two_exclusive {d} (F : Fin 2 → Space d) :
    average .exclusive 0 F = F 1 := by
  have he : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  norm_num [average, he]

theorem two_inclusive {d} (F : Fin 2 → Space d) :
    average .inclusive 0 F = (2 : ℝ)⁻¹ • (F 0 + F 1) := by
  simp [average, Fin.sum_univ_two]

/-- Independent reading of the quantity in (1.10), using a real supremum over (label,time). -/
theorem trajectoryError_eq_paperSup {d N T} (hN : 0 < N) (hT : 0 ≤ T)
    (X Y : Fin N → Path d T) : trajectoryError X Y =
      sSup (Set.range (fun it : Fin N × Time T => ‖X it.1 it.2 - Y it.1 it.2‖)) := by
  let F (it : Fin N × Time T) := ‖X it.1 it.2 - Y it.1 it.2‖
  have hall := (trajectoryError_le_iff (X := X) (Y := Y) (trajectoryError_nonneg X Y)).1 le_rfl
  have hb : BddAbove (Set.range F) := by
    refine ⟨trajectoryError X Y, ?_⟩
    rintro _ ⟨it,rfl⟩
    exact hall it.1 it.2
  let it₀ : Fin N × Time T := (⟨0,hN⟩, ⟨0, le_rfl, hT⟩)
  have hs : 0 ≤ sSup (Set.range F) :=
    (norm_nonneg _).trans (le_csSup hb (Set.mem_range_self it₀))
  apply le_antisymm
  · apply (trajectoryError_le_iff hs).2
    intro i t
    exact le_csSup hb (Set.mem_range_self (i,t))
  · apply csSup_le ⟨_, Set.mem_range_self it₀⟩
    rintro _ ⟨⟨i,t⟩, rfl⟩
    exact hall i t

/-- In (1.11) equality at the threshold counts. Compactness supplies an actual witness. -/
theorem threshold_iff_exists {d N T} (hT : 0 ≤ T) (X Y : Fin N → Path d T)
    {a : ℝ} (ha : 0 < a) : a ≤ trajectoryError X Y ↔
      ∃ (i : Fin N) (t : Time T), a ≤ ‖X i t - Y i t‖ := by
  let _ : Nonempty (Time T) := ⟨⟨0, le_rfl, hT⟩⟩
  let A : ℝ≥0 := ⟨a, ha.le⟩
  have hlt : trajectoryError X Y < a ↔ ∀ (i : Fin N) (t : Time T), ‖X i t - Y i t‖ < a := by
    change Finset.univ.sup (fun i => nndist (X i) (Y i)) < A ↔ _
    rw [Finset.sup_lt_iff (show ⊥ < A from ha)]
    simp only [Finset.mem_univ, true_implies]
    apply forall_congr'
    intro i
    change dist (X i) (Y i) < a ↔ _
    simpa only [dist_eq_norm] using
      (ContinuousMap.dist_lt_iff_of_nonempty (f := X i) (g := Y i) (C := a))
  simpa only [not_lt, not_forall] using not_congr hlt

theorem rate_pos {d : ℕ} {β : ℝ} (hβ : 0 < β) (hcut : β < 1 / ((d : ℝ)+1)) :
    0 < rate d β := by
  have hd : 0 < (d : ℝ) + 1 := by positivity
  have h := (lt_div_iff₀ hd).mp hcut
  exact lt_min (by positivity) (by linarith [mul_comm β ((d : ℝ)+1)])

/-- Read (1.10) directly with a supremum of Euclidean distances, without a path-space norm. -/
theorem momentBound_iff_paper {d N T} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (hN : 0 < N) (hT : 0 ≤ T) (X Y : Fin N → Ω → Path d T) (p r C : ℝ) :
    MomentBound p r C P N (fun ω => trajectoryError (fun i => X i ω) (fun i => Y i ω)) ↔
      let E := fun ω => sSup (Set.range (fun it : Fin N × Time T =>
        ‖X it.1 ω it.2 - Y it.1 ω it.2‖))
      Integrable (fun ω => (E ω)^p) P ∧
        (∫ ω, (E ω)^p ∂P)^(1/p) ≤ C * (N : ℝ)^(-r) := by
  simp only [MomentBound, trajectoryError_eq_paperSup hN hT]

/-- Read (1.11) directly from a particle label and a time witnessing the event. -/
theorem tailBound_iff_paper {d N T} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (hN : 0 < N) (hT : 0 ≤ T) (X Y : Fin N → Ω → Path d T) (α γ C : ℝ) :
    TailBound α γ C P N (fun ω => trajectoryError (fun i => X i ω) (fun i => Y i ω)) ↔
      P.real {ω | ∃ (i : Fin N) (t : Time T), (N : ℝ)^(-α) ≤ ‖X i ω t - Y i ω t‖}
        ≤ C * (N : ℝ)^(-γ) := by
  simp only [TailBound, threshold_iff_exists hT _ _
    (Real.rpow_pos_of_pos (by exact_mod_cast hN : 0 < (N : ℝ)) (-α))]

end ParabolicKS
