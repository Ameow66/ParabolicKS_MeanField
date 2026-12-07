module

public import ParabolicKS.StrongSolutions
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension

@[expose] public section
noncomputable section
open Real MeasureTheory ProbabilityTheory Set Function
open scoped NNReal
namespace ParabolicKS

attribute [local instance] pathMeas pathBorel

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

-- The following two finite-product identities are shared with RBMProof.DriverLaw.
theorem independent_rows {ι κ F : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace F]
    {X : ι × κ → Ω → F} (hi : iIndepFun X P) (hm : ∀ j, AEMeasurable (X j) P) :
    iIndepFun (fun i w k => X (i,k) w) P := by
  let _ := hi.isProbabilityMeasure
  let Q (i : ι) (k : κ) := P.map (X (i,k))
  let _ (i : ι) (k : κ) : IsProbabilityMeasure (Q i k) := (hasLaw_map (hm (i,k))).isProbabilityMeasure_iff.1 inferInstance
  have hX (j : ι × κ) : HasLaw (X j) (Q j.1 j.2) P := ⟨hm _,rfl⟩
  have hfull := hi.hasLaw_pi hX
  have hr : HasLaw (fun w i k => X (i,k) w) (Measure.pi fun i => Measure.pi (Q i)) P := by
    have he : HasLaw (MeasurableEquiv.curry ι κ F) (Measure.pi fun i => Measure.pi (Q i))
        (Measure.pi fun j : ι × κ => Q j.1 j.2) := by
      refine ⟨(MeasurableEquiv.curry ι κ F).measurable.aemeasurable,?_⟩
      simpa only [Measure.infinitePi_eq_pi] using Measure.infinitePi_map_curry Q
    exact he.comp hfull
  apply (iIndepFun_iff_hasLaw_pi_pi (μ := fun i => Measure.pi (Q i)) ?_).2 hr
  intro i
  exact (measurePreserving_eval (fun i => Measure.pi (Q i)) i).hasLaw.comp hr

theorem independent_paired_inputs {ι A B : Type*} [Fintype ι] [MeasurableSpace A] [MeasurableSpace B]
    {X : ι → Ω → A} {Y : ι → Ω → B} (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hmX : ∀ i, AEMeasurable (X i) P) (hmY : ∀ i, AEMeasurable (Y i) P)
    (hXY : IndepFun (fun w i => X i w) (fun w i => Y i w) P) :
    iIndepFun (fun i w => (X i w,Y i w)) P := by
  let _ := hX.isProbabilityMeasure
  let μ (i : ι) := P.map (X i)
  let ν (i : ι) := P.map (Y i)
  let _ (i : ι) : IsProbabilityMeasure (μ i) := (hasLaw_map (hmX i)).isProbabilityMeasure_iff.1 inferInstance
  let _ (i : ι) : IsProbabilityMeasure (ν i) := (hasLaw_map (hmY i)).isProbabilityMeasure_iff.1 inferInstance
  have h₁ := hX.hasLaw_pi (μ := μ) fun i => ⟨hmX i,rfl⟩
  have h₂ := hY.hasLaw_pi (μ := ν) fun i => ⟨hmY i,rfl⟩
  have hprod := hXY.hasLaw_prod h₁ h₂
  have he := (measurePreserving_arrowProdEquivProdArrow A B ι μ ν).symm.hasLaw
  have hall : HasLaw (fun w i => (X i w,Y i w)) (Measure.pi fun i => (μ i).prod (ν i)) P :=
    he.comp hprod
  apply (iIndepFun_iff_hasLaw_pi_pi (μ := fun i => (μ i).prod (ν i)) ?_).2 hall
  intro i
  exact (measurePreserving_eval (fun i => (μ i).prod (ν i)) i).hasLaw.comp hall


def brownianCylinderLaw : Measure (ℝ≥0 → ℝ) :=
  projectiveLimit BrownianReal.projectiveFamily BrownianReal.isProjectiveMeasureFamily_projectiveFamily

instance : IsProbabilityMeasure brownianCylinderLaw :=
  (isProjectiveLimit_projectiveLimit BrownianReal.isProjectiveMeasureFamily_projectiveFamily).isProbabilityMeasure

def sampleCoordinate (s : ℕ → ℝ≥0) (z : ℝ≥0 → ℝ) (n : ℕ) := z (s n)

theorem measurable_sampleCoordinate (s : ℕ → ℝ≥0) : Measurable (sampleCoordinate s) :=
  .of_eval fun n => measurable_pi_apply (s n)

def brownianSampleLaw (s : ℕ → ℝ≥0) := brownianCylinderLaw.map (sampleCoordinate s)

instance (s : ℕ → ℝ≥0) : IsProbabilityMeasure (brownianSampleLaw s) :=
  (hasLaw_map (P := brownianCylinderLaw) (measurable_sampleCoordinate s).aemeasurable).isProbabilityMeasure_iff.mp inferInstance

theorem brownian_samples_law {B : ℝ≥0 → Ω → ℝ} (hb : IsPreBrownianReal B P) (s : ℕ → ℝ≥0) :
    HasLaw (fun ω n => B (s n) ω) (brownianSampleLaw s) P := by
  let X ω n := B (s n) ω
  have hm : AEMeasurable X P := .of_eval (fun n => hb.aemeasurable _)
  refine ⟨hm,?_⟩
  let μ := brownianSampleLaw s
  let Q (I : Finset ℕ) := μ.map I.restrict
  let _ (I : Finset ℕ) : IsProbabilityMeasure (Q I) := (hasLaw_map (P := μ) I.measurable_restrict.aemeasurable).isProbabilityMeasure_iff.mp inferInstance
  apply IsProjectiveLimit.unique (P := Q) _ (fun I => rfl)
  intro I
  let J := I.image s
  let f (z : J → ℝ) (i : I) := z ⟨s i,Finset.mem_image_of_mem s i.prop⟩
  have hmf : Measurable f := .of_eval fun i => measurable_pi_apply _
  have H := (hasLaw_map (P := BrownianReal.projectiveFamily J) hmf.aemeasurable).comp (hb.hasLaw J)
  have hc : HasLaw J.restrict (BrownianReal.projectiveFamily J) brownianCylinderLaw :=
    ⟨J.measurable_restrict.aemeasurable,isProjectiveLimit_projectiveLimit BrownianReal.isProjectiveMeasureFamily_projectiveFamily J⟩
  have HC := (hasLaw_map (P := BrownianReal.projectiveFamily J) hmf.aemeasurable).comp hc
  change (P.map X).map I.restrict = (brownianCylinderLaw.map (sampleCoordinate s)).map I.restrict
  rw [AEMeasurable.map_map_of_aemeasurable I.measurable_restrict.aemeasurable hm,
    Measure.map_map I.measurable_restrict (measurable_sampleCoordinate s)]
  exact H.map_eq.trans HC.map_eq.symm

def inputLaw {d T} (ρ₀ : Space d → ℝ) (u : ℕ → Time T) : Measure (SampledInput d) :=
  (densityLaw ρ₀).prod (Measure.pi (fun _ : Fin d => brownianSampleLaw (fun n => (u n).val.toNNReal)))

theorem sampledInput_laws {d N T ρ₀} [IsProbabilityMeasure P] (D : Drivers d N P ρ₀) (u : ℕ → Time T) :
    iIndepFun (sampledInput D u) P ∧ ∀ i, HasLaw (sampledInput D u i) (inputLaw ρ₀ u) P := by
  let s (n : ℕ) := (u n).val.toNNReal
  let B (j : Fin N × Fin d) (ω : Ω) (n : ℕ) := D.motion j.1 (s n) ω j.2
  have hl j : HasLaw (B j) (brownianSampleLaw s) P := brownian_samples_law (D.brownian j.1 j.2).toIsPreBrownianReal s
  have hi : iIndepFun B P := D.noise_indep.comp (fun _ => sampleCoordinate s) (fun _ => measurable_sampleCoordinate s)
  let Y (i : Fin N) ω k := B (i,k) ω
  have hY : iIndepFun Y P := independent_rows hi (fun j => (hl j).aemeasurable)
  have hYm (i : Fin N) : AEMeasurable (Y i) P := .of_eval (fun k => (hl (i,k)).aemeasurable)
  let g (z : (Fin N × Fin d) → ℝ≥0 → ℝ) (i : Fin N) (k : Fin d) := sampleCoordinate s (z (i,k))
  have hg : Measurable g := .of_eval (fun i => .of_eval fun k => (measurable_sampleCoordinate s).comp (measurable_pi_apply (i,k)))
  have hXY : IndepFun (fun ω i => D.initial i ω) (fun ω i => Y i ω) P := D.initial_noise_indep.comp measurable_id hg
  refine ⟨independent_paired_inputs D.initial_indep hY (fun i => (D.initial_law i).aemeasurable) hYm hXY,?_⟩
  intro i
  have hYi := (iIndepFun.precomp (g := fun k : Fin d => (i,k)) (fun _ _ h => congrArg Prod.snd h) hi).hasLaw_pi (fun k => hl (i,k))
  exact (hXY.comp (measurable_pi_apply i) (measurable_pi_apply i)).hasLaw_prod (D.initial_law i) hYi

/-- One path law for all labels, sample sizes, probability spaces and conventions. -/
theorem reference_iid_law {d T χ R} (hT : 0 ≤ T) (c : Continuum d T χ R) :
    ∃ ν : Measure (Path d T), IsProbabilityMeasure ν ∧
      ∀ {N Ω} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {mode ε}
        (sys : Coupling (N := N) P c mode ε), iIndepFun sys.reference P ∧ ∀ i, HasLaw (sys.reference i) ν P := by
  let : Nonempty (Time T) := ⟨⟨0,le_rfl,hT⟩⟩
  let u := TopologicalSpace.denseSeq (Time T)
  obtain ⟨G,hG,hW⟩ := additive_driver_decoder (d := d) u (TopologicalSpace.denseRange_denseSeq _)
  obtain ⟨S,hS,H⟩ := reference_path_solver hT c
  let μ := inputLaw (c.density 0) u
  let : IsProbabilityMeasure (densityLaw (c.density 0)) := densityLaw_prob c ⟨le_rfl,hT⟩
  let : IsProbabilityMeasure μ := by dsimp [μ,inputLaw]; infer_instance
  let F := S ∘ G
  have hF : Measurable F := hS.comp hG
  refine ⟨μ.map F,(hasLaw_map (P := μ) hF.aemeasurable).isProbabilityMeasure_iff.mp inferInstance,?_⟩
  intro N Ω _ P _ mode ε sys
  have hl := sampledInput_laws sys.drivers u
  have he (i : Fin N) : sys.reference i =ᵐ[P] F ∘ sampledInput sys.drivers u i := by
    filter_upwards [hW sys.drivers,sys.reference_eq] with ω hw hω
    exact (H _ _).mpr (fun t => (hω i t).trans (by rw [hw i t]))
  exact ⟨(hl.1.comp (fun _ => F) (fun _ => hF)).congr (fun i => (he i).symm),
    fun i => ((hasLaw_map (P := μ) hF.aemeasurable).comp (hl.2 i)).congr (he i)⟩

end ParabolicKS
