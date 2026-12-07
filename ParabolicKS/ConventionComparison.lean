module

public import ParabolicKS.PathChaos
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal

namespace ParabolicKS

attribute [local instance] pathMeas pathBorel

theorem momentBound_iff_lpNorm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N p r C} {E : Ω → ℝ} (hm : AEMeasurable E P) (hE : ∀ ω,0≤E ω) (hp : 0<p) :
    MomentBound p r C P N E ↔ MemLp E (ENNReal.ofReal p) P ∧
      lpNorm E (ENNReal.ofReal p) P ≤ C*(N:ℝ)^(-r) := by
  have h := integrable_norm_rpow_iff (p := ENNReal.ofReal p) hm.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  have h' := lpNorm_eq_integral_norm_rpow_toReal (p := ENNReal.ofReal p) (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hm.aestronglyMeasurable
  simp only [ENNReal.toReal_ofReal hp.le,Real.norm_eq_abs,abs_of_nonneg (hE _)] at h h'
  simp only [MomentBound,h,h',one_div]

/-- On common drivers both conventions can use the very same reference path.
Their maximum path distance has at most twice the constant in the single-system bound. -/
theorem coupled_conventions {d : ℕ} {T χ R β p : ℝ} (hd : 2≤d) (hT : 0<T) (hχ : 0<χ)
    (hβ : 0<β) (hcut : β<1/((d:ℝ)+1)) (hp : 1≤p) :
    ∃ C : ℝ, 0<C ∧ ∀ {N Ω} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {c : Continuum d T χ R} (D : Drivers d N P (c.density 0)) (_ : 2≤N),
      ∃ (I : Coupling (N := N) P c .inclusive (cutoff N β))
        (J : Coupling (N := N) P c .exclusive (cutoff N β)),
        I.drivers=D ∧ J.drivers=D ∧ I.reference=J.reference ∧
        MomentBound p (rate d β) C P N (fun ω => trajectoryError (fun i => I.particle i ω) (fun i => I.reference i ω)) ∧
        MomentBound p (rate d β) C P N (fun ω => trajectoryError (fun i => J.particle i ω) (fun i => J.reference i ω)) ∧
        MomentBound p (rate d β) (2*C) P N (fun ω => trajectoryError (fun i => I.particle i ω) (fun i => J.particle i ω)) := by
  obtain ⟨C,hC,H⟩ := uniform_trajectory_moments d hd T χ R β hT hχ hβ hcut p hp
  refine ⟨C,hC,?_⟩
  intro N Ω _ P _ c D hN
  have hε := (cutoff_scale_bounds hd hN hχ.le hβ hcut).1
  obtain ⟨I,hI⟩ := exists_coupling c D .inclusive hd hN hT.le hχ.le hε
  obtain ⟨J₀,hJ₀⟩ := exists_coupling c D .exclusive hd hN hT.le hχ.le hε
  let J : Coupling (N := N) P c .exclusive (cutoff N β) :=
    { J₀ with reference := I.reference, reference_meas := I.reference_meas,
              reference_eq := by simpa only [hJ₀,hI] using I.reference_eq }
  have h₁ := H N hN .inclusive c Ω P I
  have h₂ := H N hN .exclusive c Ω P J
  refine ⟨I,J,hI,hJ₀,rfl,h₁,h₂,?_⟩
  let X (ω : Ω) (i : Fin N) := I.particle i ω
  let Y (ω : Ω) (i : Fin N) := I.reference i ω
  let Z (ω : Ω) (i : Fin N) := J.particle i ω
  let A (ω : Ω) := dist (X ω) (Y ω)
  let B (ω : Ω) := dist (Z ω) (Y ω)
  let e (ω : Ω) := dist (X ω) (Z ω)
  have hX : AEMeasurable X P := .of_eval I.particle_meas
  have hZ : AEMeasurable Z P := .of_eval J.particle_meas
  have hm : AEMeasurable e P := hX.dist hZ
  have hp₀ : 0<p := by linarith
  have hp' : 1≤ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  obtain ⟨hA,hAn⟩ := (momentBound_iff_lpNorm (physicalTrajectoryError_aemeasurable I)
    (fun ω => trajectoryError_nonneg _ _) hp₀).mp h₁
  obtain ⟨hB,hBn⟩ := (momentBound_iff_lpNorm (physicalTrajectoryError_aemeasurable J)
    (fun ω => trajectoryError_nonneg _ _) hp₀).mp h₂
  change MemLp A _ _ at hA
  change MemLp B _ _ at hB
  have he (ω : Ω) : ‖e ω‖ ≤ (A+B) ω := by
    rw [Real.norm_eq_abs,abs_of_nonneg (dist_nonneg : 0≤dist (X ω) (Z ω))]
    exact dist_triangle_right _ _ _
  apply (momentBound_iff_lpNorm hm (fun _ => dist_nonneg) hp₀).mpr
  refine ⟨(hA.add hB).mono' hm.aestronglyMeasurable (ae_of_all _ he),?_⟩
  apply (lpNorm_mono_real (hA.add hB) he).trans
  apply (lpNorm_add_le hA hp').trans
  exact (add_le_add hAn hBn).trans_eq (by ring)

end ParabolicKS
