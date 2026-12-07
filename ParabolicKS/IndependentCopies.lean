module

public import ParabolicKS.ReferenceLaw

@[expose] public section
noncomputable section
open Real MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal Topology

namespace ParabolicKS

theorem measurable_brownian_version {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hb : IsBrownianReal B P) :
    ∃ V : Ω → ℝ≥0 → ℝ, Measurable V ∧ (∀ᵐ ω ∂P, ∀ t, V ω t = B t ω) ∧
      IsBrownianReal (fun t ω => V ω t) P := by
  let u := TopologicalSpace.denseSeq ℝ≥0
  have hu : DenseRange u := TopologicalSpace.denseRange_denseSeq _
  have hs (t : ℝ≥0) : ∃ k : ℕ → ℕ, Tendsto (u ∘ k) atTop (𝓝 t) := by
    obtain ⟨z,hz,H⟩ := mem_closure_iff_seq_limit.mp (hu t)
    choose k hk using hz
    exact ⟨k,by simpa only [Function.comp_def,hk] using H⟩
  choose k hk using hs
  let bm n := (hb.toIsPreBrownianReal.aemeasurable (u n)).mk (B (u n))
  have hm n : Measurable (bm n) := (hb.toIsPreBrownianReal.aemeasurable (u n)).measurable_mk
  let V (ω : Ω) (t : ℝ≥0) := liminf (fun n => bm (k t n) ω) atTop
  have hV : Measurable V := .of_eval (fun t => Measurable.liminf (fun n => hm (k t n)))
  have he : ∀ᵐ ω ∂P, ∀ t, V ω t = B t ω := by
    filter_upwards [hb.cont,ae_all_iff.2 (fun n => (hb.toIsPreBrownianReal.aemeasurable (u n)).ae_eq_mk)] with ω hc hω t
    have he (n : ℕ) : B (u n) ω = bm n ω := hω n
    exact (show Tendsto (fun n => bm (k t n) ω) atTop (𝓝 (B t ω)) by
      simpa only [← he,Function.comp_def] using (hc.tendsto t).comp (hk t)).liminf_eq
  refine ⟨V,hV,he,⟨hb.toIsPreBrownianReal.congr (fun t => he.mono (fun ω H => (H t).symm)),?_⟩⟩
  filter_upwards [he,hb.cont] with ω hω hc
  simpa only [hω] using hc

abbrev CopySpace (d N : ℕ) (Ω : Type*) := (Fin N → Space d) × ((Fin N × Fin d) → Ω)

def copyMeasure (d N : ℕ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure (Space d)) (P : Measure Ω) :
    Measure (CopySpace d N Ω) := (Measure.pi (fun _ : Fin N => μ)).prod (Measure.pi (fun _ : Fin N × Fin d => P))

instance {d N Ω} [MeasurableSpace Ω] {μ : Measure (Space d)} {P : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure P] : IsProbabilityMeasure (copyMeasure d N μ P) := by
  unfold copyMeasure; infer_instance

/-- Arbitrarily many independent initial positions and Brownian coordinates, using an
ordinary finite product of the given initial measure and copies of one scalar Brownian space. -/
theorem copy_drivers {d N Ω} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ρ₀ : Space d → ℝ} [IsProbabilityMeasure (densityLaw ρ₀)] {B : ℝ≥0 → Ω → ℝ} (hb : IsBrownianReal B P) :
    Nonempty (Drivers d N (copyMeasure d N (densityLaw ρ₀) P) ρ₀) := by
  obtain ⟨V,hV,_,hB⟩ := measurable_brownian_version hb
  let μ := densityLaw ρ₀
  let ν := Measure.pi (fun _ : Fin N => μ)
  let Q := Measure.pi (fun _ : Fin N × Fin d => P)
  let M := copyMeasure d N μ P
  have hfst : MeasurePreserving Prod.fst M ν := measurePreserving_fst
  have hsnd : MeasurePreserving Prod.snd M Q := measurePreserving_snd
  let x (i : Fin N) (z : CopySpace d N Ω) := z.1 i
  let y (j : Fin N × Fin d) (z : CopySpace d N Ω) := z.2 j
  have hx (i : Fin N) : MeasurePreserving (x i) M μ := (measurePreserving_eval _ i).comp hfst
  have hy (j : Fin N × Fin d) : MeasurePreserving (y j) M P := (measurePreserving_eval _ j).comp hsnd
  have hxi : iIndepFun x M := (iIndepFun_iff_hasLaw_pi_pi (fun i => (hx i).hasLaw)).mpr hfst.hasLaw
  have hyi : iIndepFun y M := (iIndepFun_iff_hasLaw_pi_pi (fun j => (hy j).hasLaw)).mpr hsnd.hasLaw
  let W (i : Fin N) (t : ℝ≥0) (z : CopySpace d N Ω) := (WithLp.toLp 2 (fun k : Fin d => V (y (i,k) z) t) : Space d)
  have hw (i : Fin N) (k : Fin d) : IsBrownianReal (fun t z => W i t z k) M :=
    ⟨⟨fun I => (hB.hasLaw I).comp (hy (i,k)).hasLaw⟩,(hy (i,k)).quasiMeasurePreserving.ae hB.cont⟩
  let g (z : (Fin N × Fin d) → Ω) (j : Fin N × Fin d) := V (z j)
  have hg : Measurable g := .of_eval (fun j => hV.comp (measurable_pi_apply j))
  exact ⟨{ initial := x, motion := W, initial_law := fun i => (hx i).hasLaw, initial_indep := hxi
           brownian := hw, noise_indep := hyi.comp (fun _ => V) (fun _ => hV)
           initial_noise_indep := indepFun_prod (measurable_id (α := Fin N → Space d)) hg }⟩

end ParabolicKS
