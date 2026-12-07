module

public import ParabolicKS.Audit

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace ParabolicKS

universe u

/-- A second transcription from the printed theorem. The cutoff and rate are literal.
The moment uses a supremum of Euclidean distances; the tail has a time and label witness.
The only shared research-specific types are the physical continuum and coupled equations. -/
def PaperStatement : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ T χ R β : ℝ, 0 < T → 0 < χ → 0 < β → β < 1 / ((d : ℝ)+1) →
    let r := min (β/2) ((1-((d : ℝ)+1)*β)/2)
    (∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ), 2 ≤ N → ∀ (mode : Convention) (c : Continuum d T χ R)
        (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (s : Coupling (N := N) P c mode ((N : ℝ)^(-β))),
        let E := fun ω => sSup (Set.range (fun it : Fin N × Icc (0 : ℝ) T =>
          ‖s.particle it.1 ω it.2 - s.reference it.1 ω it.2‖))
        Integrable (fun ω => (E ω)^p) P ∧
          (∫ ω, (E ω)^p ∂P)^(1/p) ≤ C * (N : ℝ)^(-r)) ∧
    (∀ α : ℝ, 0 < α → α < r → ∀ γ : ℝ, 0 < γ → ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ), 2 ≤ N → ∀ (mode : Convention) (c : Continuum d T χ R)
        (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (s : Coupling (N := N) P c mode ((N : ℝ)^(-β))),
        P.real {ω | ∃ (i : Fin N) (t : Icc (0 : ℝ) T),
          (N : ℝ)^(-α) ≤ ‖s.particle i ω t - s.reference i ω t‖} ≤ C * (N : ℝ)^(-γ))

theorem theorem11Target_iff_paper : Theorem11Target.{u} ↔ PaperStatement.{u} := by
  constructor
  · intro H d hd T χ R β hT hχ hβ hcut
    obtain ⟨hm, ht⟩ := H d hd T χ R β hT hχ hβ hcut
    constructor
    · intro p hp
      obtain ⟨C,hC,h⟩ := hm p hp
      refine ⟨C,hC,?_⟩
      intro N hN mode c Ω _ P _ s
      exact (momentBound_iff_paper P (by omega) hT.le s.particle s.reference p (rate d β) C).mp
        (h N hN mode c Ω P s)
    · intro α hα hr γ hγ
      obtain ⟨C,hC,h⟩ := ht α hα hr γ hγ
      refine ⟨C,hC,?_⟩
      intro N hN mode c Ω _ P _ s
      exact (tailBound_iff_paper P (by omega) hT.le s.particle s.reference α γ C).mp
        (h N hN mode c Ω P s)
  · intro H d hd T χ R β hT hχ hβ hcut
    obtain ⟨hm, ht⟩ := H d hd T χ R β hT hχ hβ hcut
    constructor
    · intro p hp
      obtain ⟨C,hC,h⟩ := hm p hp
      refine ⟨C,hC,?_⟩
      intro N hN mode c Ω _ P _ s
      exact (momentBound_iff_paper P (by omega) hT.le s.particle s.reference p (rate d β) C).mpr
        (h N hN mode c Ω P s)
    · intro α hα hr γ hγ
      obtain ⟨C,hC,h⟩ := ht α hα hr γ hγ
      refine ⟨C,hC,?_⟩
      intro N hN mode c Ω _ P _ s
      exact (tailBound_iff_paper P (by omega) hT.le s.particle s.reference α γ C).mpr
        (h N hN mode c Ω P s)

end ParabolicKS
