module

public import ParabolicKS.Model

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal

namespace ParabolicKS

def trajectoryError {d N T} (X Y : Fin N → Path d T) : ℝ :=
  (Finset.univ.sup (fun i => nndist (X i) (Y i)) : ℝ≥0)

theorem trajectoryError_nonneg {d N T} (X Y : Fin N → Path d T) :
    0 ≤ trajectoryError X Y := NNReal.coe_nonneg _

/-- Verifies that the compact-path metric in the target controls every time and label. -/
theorem trajectoryError_le_iff {d N T} {X Y : Fin N → Path d T} {a : ℝ} (ha : 0 ≤ a) :
    trajectoryError X Y ≤ a ↔ ∀ i t, ‖X i t - Y i t‖ ≤ a := by
  let A : ℝ≥0 := ⟨a, ha⟩
  change Finset.univ.sup (fun i => nndist (X i) (Y i)) ≤ A ↔ _
  simp only [Finset.sup_le_iff, Finset.mem_univ, true_implies]
  apply forall_congr'
  intro i
  change dist (X i) (Y i) ≤ a ↔ _
  simpa only [dist_eq_norm] using (ContinuousMap.dist_le (f := X i) (g := Y i) ha)

universe u

/-- The common quantifiers come *inside* the choice of constants, including the probability
space, the continuum solution and its degradation rate. -/
def AllSystems (d : ℕ) (T χ R β : ℝ)
    (Q : ∀ {Ω : Type u} [MeasurableSpace Ω], Measure Ω → ℕ → (Ω → ℝ) → Prop) : Prop :=
  ∀ (N : ℕ), 2 ≤ N → ∀ (mode : Convention) (c : Continuum d T χ R)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (s : Coupling (N := N) P c mode (cutoff N β)),
    Q P N (fun ω => trajectoryError (fun i => s.particle i ω) (fun i => s.reference i ω))

def MomentBound {Ω : Type*} [MeasurableSpace Ω] (p r C : ℝ)
    (P : Measure Ω) (N : ℕ) (E : Ω → ℝ) : Prop :=
  Integrable (fun ω => (E ω) ^ p) P ∧
    (∫ ω, (E ω) ^ p ∂P) ^ (1 / p) ≤ C * (N : ℝ) ^ (-r)

def TailBound {Ω : Type*} [MeasurableSpace Ω] (α γ C : ℝ)
    (P : Measure Ω) (N : ℕ) (E : Ω → ℝ) : Prop :=
  P.real {ω | (N : ℝ) ^ (-α) ≤ E ω} ≤ C * (N : ℝ) ^ (-γ)

def MomentClaim (d : ℕ) (T χ R β : ℝ) : Prop :=
  ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧
    AllSystems.{u} d T χ R β (MomentBound p (rate d β) C)

def TailClaim (d : ℕ) (T χ R β : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → α < rate d β → ∀ γ : ℝ, 0 < γ → ∃ C : ℝ, 0 < C ∧
    AllSystems.{u} d T χ R β (TailBound α γ C)

/-- Target only: asserting this proposition as a theorem requires proving the uniform moment bound. -/
def Theorem11Target : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ T χ R β : ℝ, 0 < T → 0 < χ → 0 < β →
    β < 1 / ((d : ℝ) + 1) →
    MomentClaim.{u} d T χ R β ∧ TailClaim.{u} d T χ R β

end ParabolicKS
