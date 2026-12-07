module

public import ParabolicKS.MainTheorem
public import ParabolicKS.StrongSolutions

@[expose] public section
noncomputable section
open Real MeasureTheory Set

namespace ParabolicKS

/-- Theorem 1.1 starting with the continuum solution and the driving random
variables alone. One coupled solution on the given space satisfies all the
moment and tail bounds simultaneously. Each family of constants is chosen
before the particle number, the history convention, and the physical inputs. -/
theorem theorem11_from_drivers {d : ℕ} {T χ R β : ℝ} (hd : 2≤d) (hT : 0<T)
    (hχ : 0<χ) (hβ : 0<β) (hcut : β<1/((d:ℝ)+1)) :
    ∃ (C : Ici (1:ℝ) → ℝ) (A : Ioo (0:ℝ) (rate d β) → Ioi (0:ℝ) → ℝ),
      (∀ p,0<C p) ∧ (∀ α γ,0<A α γ) ∧
      ∀ {N Ω} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {c : Continuum d T χ R} (D : Drivers d N P (c.density 0)) (_ : 2≤N) (mode : Convention),
        ∃ sys : Coupling (N := N) P c mode (cutoff N β), sys.drivers=D ∧
          let E ω := trajectoryError (fun i => sys.particle i ω) (fun i => sys.reference i ω)
          (∀ p : Ici (1:ℝ), MomentBound p.val (rate d β) (C p) P N E) ∧
          ∀ (α : Ioo (0:ℝ) (rate d β)) (γ : Ioi (0:ℝ)), TailBound α.val γ.val (A α γ) P N E := by
  obtain ⟨hm,ht⟩ := theorem11 d hd T χ R β hT hχ hβ hcut
  let C (p : Ici (1:ℝ)) := (hm p.val p.prop).choose
  let A (α : Ioo (0:ℝ) (rate d β)) (γ : Ioi (0:ℝ)) :=
    (ht α.val α.prop.1 α.prop.2 γ.val γ.prop).choose
  refine ⟨C,A,fun p => (hm p.val p.prop).choose_spec.1,
    fun α γ => (ht α.val α.prop.1 α.prop.2 γ.val γ.prop).choose_spec.1,?_⟩
  intro N Ω _ P _ c D hN mode
  obtain ⟨sys,hsys⟩ := exists_coupling c D mode hd hN hT.le hχ.le (cutoff_scale_bounds hd hN hχ.le hβ hcut).1
  exact ⟨sys,hsys,fun p => (hm p.val p.prop).choose_spec.2 N hN mode c Ω P sys,
    fun α γ => (ht α.val α.prop.1 α.prop.2 γ.val γ.prop).choose_spec.2 N hN mode c Ω P sys⟩

end ParabolicKS
