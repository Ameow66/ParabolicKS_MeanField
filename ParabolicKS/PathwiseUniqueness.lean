module

public import ParabolicKS.Exchangeability

@[expose] public section
noncomputable section
open Real MeasureTheory Set

namespace ParabolicKS

/-- Fixed positive cutoff. Any two solutions with the same initial conditions,
Brownian paths and history convention agree, almost surely for all tags and times. -/
theorem coupled_pathwise_uniqueness {d N T χ R ε Ω} [MeasurableSpace Ω] {P : Measure Ω}
    {c : Continuum d T χ R} {mode} (I J : Coupling (N := N) P c mode ε) (hD : I.drivers=J.drivers)
    (hd : 2≤d) (hN : 2≤N) (hT : 0≤T) (hχ : 0≤χ) (hε : 0<ε) :
    ∀ᵐ ω ∂P, (∀ i,I.particle i ω=J.particle i ω) ∧ ∀ i,I.reference i ω=J.reference i ω := by
  let : Nonempty (Time T) := ⟨⟨0,le_rfl,hT⟩⟩
  let u := TopologicalSpace.denseSeq (Time T)
  obtain ⟨G,_,hW⟩ := additive_driver_decoder (d := d) u (TopologicalSpace.denseRange_denseSeq _)
  obtain ⟨S,_,H⟩ := particle_path_solver hd hN hT hχ hε c mode
  obtain ⟨F,_,hF⟩ := reference_path_solver hT c
  filter_upwards [hW J.drivers,I.particle_eq,J.particle_eq,I.reference_eq,J.reference_eq] with ω hw hI hJ hrI hrJ
  rw [hD] at hI hrI
  let W i := G (sampledInput J.drivers u i ω)
  have h₁ : (fun i => I.particle i ω)=S W := (H _ _).mpr (fun i t => (hI i t).trans (by dsimp only [W]; rw [hw]; rfl))
  have h₂ : (fun i => J.particle i ω)=S W := (H _ _).mpr (fun i t => (hJ i t).trans (by dsimp only [W]; rw [hw]; rfl))
  refine ⟨congrFun (h₁.trans h₂.symm),?_⟩
  intro i
  have h₃ : I.reference i ω=F (W i) := (hF _ _).mpr (fun t => (hrI i t).trans (by dsimp only [W]; rw [hw]))
  have h₄ : J.reference i ω=F (W i) := (hF _ _).mpr (fun t => (hrJ i t).trans (by dsimp only [W]; rw [hw]))
  exact h₃.trans h₄.symm

end ParabolicKS
