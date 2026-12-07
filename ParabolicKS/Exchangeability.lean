module

public import ParabolicKS.ReferenceLaw

@[expose] public section
noncomputable section
open Real MeasureTheory ProbabilityTheory Set Function

namespace ParabolicKS

attribute [local instance] pathMeas pathBorel

theorem average_relabel {d N} (mode : Convention) (e : Equiv.Perm (Fin N))
    (i : Fin N) (F : Fin N → Space d) :
    average mode i (fun j => F (e j)) = average mode (e i) F := by
  have h := Equiv.sum_comp e F
  cases mode with
  | inclusive => simp only [average,h]
  | exclusive =>
    simp only [average]
    congr 1
    have h₁ := Finset.sum_erase_add (s := Finset.univ) (fun j => F (e j)) (Finset.mem_univ i)
    have h₂ := Finset.sum_erase_add (s := Finset.univ) F (Finset.mem_univ (e i))
    apply add_right_cancel (b := F (e i))
    exact h₁.trans (h.trans h₂.symm)

/-- Proposition 2.1, permutation invariance of the entire interacting path law,
for each fixed cutoff and either self-history convention. -/
theorem particle_exchangeable {d N T χ R ε Ω} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : Continuum d T χ R} {mode} (sys : Coupling (N := N) P c mode ε)
    (hd : 2≤d) (hN : 2≤N) (hT : 0≤T) (hχ : 0≤χ) (hε : 0<ε) (e : Equiv.Perm (Fin N)) :
    P.map (fun ω i => sys.particle (e i) ω)=P.map (fun ω i => sys.particle i ω) := by
  let : Nonempty (Time T) := ⟨⟨0,le_rfl,hT⟩⟩
  let u := TopologicalSpace.denseSeq (Time T)
  let μ := inputLaw (c.density 0) u
  let : IsProbabilityMeasure (densityLaw (c.density 0)) := densityLaw_prob c ⟨le_rfl,hT⟩
  let : IsProbabilityMeasure μ := by dsimp [μ,inputLaw]; infer_instance
  obtain ⟨G,hG,hW⟩ := additive_driver_decoder (d := d) u (TopologicalSpace.denseRange_denseSeq _)
  obtain ⟨S,hS,H⟩ := particle_path_solver hd hN hT hχ hε c mode
  let F (z : Fin N → SampledInput d) := S (fun i => G (z i))
  have hF : Measurable F := hS.comp (.of_eval fun i => hG.comp (measurable_pi_apply i))
  obtain ⟨hi,hl⟩ := sampledInput_laws sys.drivers u
  have h₁ := hi.hasLaw_pi hl
  have h₂ := (iIndepFun.precomp (g := fun i => e i) e.injective hi).hasLaw_pi (fun i => hl (e i))
  have hmap := hasLaw_map (P := Measure.pi (fun _ : Fin N => μ)) hF.aemeasurable
  have hX : (fun ω i => sys.particle i ω) =ᵐ[P] F ∘ (fun ω i => sampledInput sys.drivers u i ω) := by
    filter_upwards [hW sys.drivers,sys.particle_eq] with ω hw hx
    exact (H _ _).mpr (fun i t => (hx i t).trans (by rw [hw i t]; rfl))
  have hZ : (fun ω i => sys.particle (e i) ω) =ᵐ[P] F ∘ (fun ω i => sampledInput sys.drivers u (e i) ω) := by
    filter_upwards [hW sys.drivers,sys.particle_eq] with ω hw hx
    apply (H _ _).mpr
    intro i t
    rw [hw (e i) t,hx (e i) t]
    congr 1
    apply intervalIntegral.integral_congr
    intro r _
    let x := atTime (sys.particle (e i) ω) r
    exact congrArg (initialDrift χ c.decay c.initialGradient r x + ·)
      (average_relabel mode e i (fun j => source χ c.decay ε (sys.particle j ω) r x)).symm
  exact ((hmap.comp h₂).congr hZ).map_eq.trans ((hmap.comp h₁).congr hX).map_eq.symm

end ParabolicKS
