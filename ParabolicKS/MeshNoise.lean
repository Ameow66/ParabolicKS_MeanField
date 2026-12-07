module

public import ParabolicKS.Fourier

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace ParabolicKS

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

-- Product-law arguments adapted from RBMProof.RestartLaw; only the Brownian input is used here.
private theorem independent_arrays {ι A B : Type*} [Fintype ι] [MeasurableSpace A] [MeasurableSpace B]
    {X : ι → Ω → A} {Y : ι → Ω → B} (hi : iIndepFun (fun i w => (X i w,Y i w)) P)
    (hmX : ∀ i, AEMeasurable (X i) P) (hmY : ∀ i, AEMeasurable (Y i) P)
    (hXY : ∀ i, IndepFun (X i) (Y i) P) : IndepFun (fun w i => X i w) (fun w i => Y i w) P := by
  let _ := hi.isProbabilityMeasure
  let μ (i : ι) := P.map (X i)
  let ν (i : ι) := P.map (Y i)
  let _ (i : ι) : IsProbabilityMeasure (μ i) := (hasLaw_map (hmX i)).isProbabilityMeasure_iff.1 inferInstance
  let _ (i : ι) : IsProbabilityMeasure (ν i) := (hasLaw_map (hmY i)).isProbabilityMeasure_iff.1 inferInstance
  have h₁ : iIndepFun X P := hi.comp (fun _ => Prod.fst) (fun _ => measurable_fst)
  have h₂ : iIndepFun Y P := hi.comp (fun _ => Prod.snd) (fun _ => measurable_snd)
  have hgrid := hi.hasLaw_pi (μ := fun i => (μ i).prod (ν i)) fun i =>
    (hXY i).hasLaw_prod (hasLaw_map (hmX i)) (hasLaw_map (hmY i))
  apply (indepFun_iff_hasLaw_prodMk_prod (h₁.hasLaw_pi (fun i => hasLaw_map (hmX i)))
    (h₂.hasLaw_pi (fun i => hasLaw_map (hmY i)))).2
  exact (measurePreserving_arrowProdEquivProdArrow A B ι μ ν).hasLaw.comp hgrid

private theorem adjoin_independent {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    [IsProbabilityMeasure P] {X : Ω → A} {Y : Ω → B} {Z : Ω → C}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hXY : IndepFun X (fun w => (Y w,Z w)) P) (hYZ : IndepFun Y Z P) :
    IndepFun (fun w => (X w,Y w)) Z P := by
  let μ := P.map X
  let ν := P.map Y
  let κ := P.map Z
  let _ : IsProbabilityMeasure μ := (hasLaw_map hX).isProbabilityMeasure_iff.1 inferInstance
  let _ : IsProbabilityMeasure ν := (hasLaw_map hY).isProbabilityMeasure_iff.1 inferInstance
  let _ : IsProbabilityMeasure κ := (hasLaw_map hZ).isProbabilityMeasure_iff.1 inferInstance
  have h₁ : IndepFun X Y P := hXY.comp measurable_id measurable_fst
  apply (indepFun_iff_hasLaw_prodMk_prod (h₁.hasLaw_prod (hasLaw_map hX) (hasLaw_map hY)) (hasLaw_map hZ)).2
  exact (measurePreserving_prodAssoc μ ν κ).symm.hasLaw.comp
    (hXY.hasLaw_prod (hasLaw_map hX) (hYZ.hasLaw_prod (hasLaw_map hY) (hasLaw_map hZ)))

/-- At any time s, the next whole noise increment is independent of every initial
position and any countable list of past observations of every Brownian coordinate. -/
theorem mesh_increment_indep_past {d N : ℕ} [IsProbabilityMeasure P] {ρ₀}
    (D : Drivers d N P ρ₀) (s Δ : ℝ≥0) (u : ℕ → Iic s) :
    IndepFun (fun ω => (fun i => D.initial i ω, fun (ik : Fin N × Fin d) n =>
      D.motion ik.1 (u n) ω ik.2))
      (fun ω (ik : Fin N × Fin d) => D.motion ik.1 (s+Δ) ω ik.2 - D.motion ik.1 s ω ik.2) P := by
  let past (ik : Fin N × Fin d) (ω : Ω) (n : ℕ) := D.motion ik.1 (u n) ω ik.2
  let inc (ik : Fin N × Fin d) (ω : Ω) := D.motion ik.1 (s+Δ) ω ik.2 - D.motion ik.1 s ω ik.2
  let sample (w : ℝ≥0 → ℝ) (n : ℕ) := w (u n)
  let diff (w : ℝ≥0 → ℝ) := w (s+Δ) - w s
  have hm : Measurable sample := .of_eval fun _ => measurable_pi_apply _
  have hn : Measurable diff := (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hboth : iIndepFun (fun ik ω => (past ik ω, inc ik ω)) P :=
    D.noise_indep.comp (fun _ w => (sample w, diff w)) (fun _ => hm.prodMk hn)
  have hp (ik) : AEMeasurable (past ik) P := .of_eval fun _ =>
    (D.brownian ik.1 ik.2).aemeasurable _
  have hi (ik) : AEMeasurable (inc ik) P :=
    ((D.brownian ik.1 ik.2).aemeasurable _).sub ((D.brownian ik.1 ik.2).aemeasurable _)
  have hind (ik) : IndepFun (past ik) (inc ik) P :=
    ((D.brownian ik.1 ik.2).indepFun_shift s).symm.comp
      (show Measurable (fun (w : Iic s → ℝ) n => w (u n)) from .of_eval fun _ => measurable_pi_apply _)
      (measurable_pi_apply Δ)
  let pack (w : (Fin N × Fin d) → ℝ≥0 → ℝ) := (fun ik => sample (w ik), fun ik => diff (w ik))
  have hpack : Measurable pack := (Measurable.of_eval (fun ik => hm.comp (measurable_pi_apply ik))).prodMk
    (.of_eval fun ik => hn.comp (measurable_pi_apply ik))
  exact adjoin_independent (.of_eval fun i => (D.initial_law i).aemeasurable)
    (.of_eval hp) (.of_eval hi) (D.initial_noise_indep.comp measurable_id hpack)
    (independent_arrays hboth hp hi hind)

end ParabolicKS
