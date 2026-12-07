module

public import ParabolicKS.ReferenceMarginal

@[expose] public section
noncomputable section
open Real MeasureTheory ProbabilityTheory Set Function
open scoped NNReal

namespace ParabolicKS

attribute [local instance] pathMeas pathBorel

/-- Corollary 1.2 in both path and position metrics. The same constant and product
path law apply to all distinct tags and all common observation times. -/
theorem corollary12 {d : ℕ} {T χ R β : ℝ} (hd : 2 ≤ d) (hT : 0 < T) (hχ : 0 < χ)
    (hβ : 0 < β) (hcut : β<1/((d:ℝ)+1)) :
    ∃ C : ℝ, 0<C ∧ ∀ c : Continuum d T χ R, ∃ ν : Measure (Path d T), IsProbabilityMeasure ν ∧
      ∀ {N k Ω} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {mode}
        (sys : Coupling (N := N) P c mode (cutoff N β)) (_ : 2 ≤ N) (j : Fin k ↪ Fin N),
        (∀ i, HasLaw (sys.reference i) ν P) ∧ (∀ t : Time T, ν.map (fun Z => Z t)=densityLaw (c.density t.val)) ∧
        (∀ f : (Fin k → Path d T) → ℝ, LipschitzWith 1 f → (∀ z, |f z|≤1) →
          |(∫ ω,f (fun l => sys.particle (j l) ω) ∂P)-(∫ z,f z ∂Measure.pi (fun _ : Fin k => ν))| ≤ C*(N:ℝ)^(-rate d β)) ∧
        ∀ (t : Time T) (f : (Fin k → Space d) → ℝ), LipschitzWith 1 f → (∀ z, |f z|≤1) →
          |(∫ ω,f (fun l => sys.particle (j l) ω t) ∂P)-
            (∫ z,f z ∂Measure.pi (fun _ : Fin k => densityLaw (c.density t.val)))| ≤ C*(N:ℝ)^(-rate d β) := by
  obtain ⟨C,hC,H⟩ := uniform_trajectory_moments d hd T χ R β hT hχ hβ hcut 1 le_rfl
  refine ⟨C,hC,fun c => ?_⟩
  obtain ⟨ν,hν,hY⟩ := reference_iid_law hT.le c
  refine ⟨ν,hν,?_⟩
  intro N k Ω _ P _ mode sys hN j
  obtain ⟨hind,hl⟩ := hY sys
  have hM := H N hN mode c Ω P sys
  have hpath (f : (Fin k → Path d T) → ℝ) (hf : LipschitzWith 1 f) (hsize : ∀ z,|f z|≤1) :=
    tagged_path_test sys hind hl hM j f hf hsize
  have htime (t : Time T) : ν.map (fun Z => Z t)=densityLaw (c.density t.val) := by
    let i : Fin N := ⟨0,by omega⟩
    have h₁ := ((hasLaw_map (P := ν) (continuous_eval_const t).measurable.aemeasurable).comp (hl i)).map_eq
    exact h₁.symm.trans (reference_marginal sys hd hT hχ i t).map_eq
  refine ⟨hl,htime,fun f hf hs => by simpa only [NNReal.coe_one,one_mul] using hpath f hf hs,?_⟩
  intro t f hf hs
  let ev (Z : Fin k → Path d T) (l : Fin k) := Z l t
  have hLip : LipschitzWith 1 ev := LipschitzWith.of_dist_le_mul fun X Y => by
    rw [NNReal.coe_one,one_mul]
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro l
    exact (ContinuousMap.dist_apply_le_dist (f := X l) (g := Y l) t).trans (dist_le_pi_dist X Y l)
  let f' := f ∘ ev
  have hf' : LipschitzWith 1 f' := by simpa only [one_mul] using hf.comp hLip
  have h := hpath f' hf' (fun z => hs (ev z))
  have htag := (iIndepFun.precomp (g := fun l => j l) j.injective hind).hasLaw_pi (fun l => hl (j l))
  have htag' := ((iIndepFun.precomp (g := fun l => j l) j.injective hind).comp
    (fun _ (Z : Path d T) => Z t) (fun _ => (continuous_eval_const t).measurable)).hasLaw_pi
    (fun l => reference_marginal sys hd hT hχ (j l) t)
  have he : (∫ z,f' z ∂Measure.pi (fun _ : Fin k => ν)) =
      ∫ z,f z ∂Measure.pi (fun _ : Fin k => densityLaw (c.density t.val)) :=
    (htag.integral_comp (f := f') hf'.continuous.aestronglyMeasurable).symm.trans
      (htag'.integral_comp (f := f) hf.continuous.aestronglyMeasurable)
  rw [he,NNReal.coe_one,one_mul] at h
  exact h

end ParabolicKS
