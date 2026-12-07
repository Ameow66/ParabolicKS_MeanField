module

public import ParabolicKS.MainTheorem
public import ParabolicKS.ReferenceLaw
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section
noncomputable section
open Real MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal Topology

namespace ParabolicKS

attribute [local instance] pathMeas pathBorel

theorem tagged_path_distance {d N T k} (X Y : Fin N → Path d T) (j : Fin k → Fin N) :
    dist (fun l => X (j l)) (fun l => Y (j l)) ≤ trajectoryError X Y :=
  (dist_pi_le_iff (trajectoryError_nonneg _ _)).mpr (fun l => dist_le_pi_dist X Y (j l))

theorem expectation_distance {Ω E} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X Y : Ω → E} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (f : E → ℝ)
    {L : ℝ≥0} (hL : LipschitzWith L f) {B : ℝ} (hb : ∀ z, |f z| ≤ B)
    {e : Ω → ℝ} (he : ∀ ω, dist (X ω) (Y ω) ≤ e ω) (hi : Integrable e P) :
    |(∫ ω,f (X ω) ∂P)-(∫ ω,f (Y ω) ∂P)| ≤ L*∫ ω,e ω ∂P := by
  have hI {Z : Ω → E} (hZ : AEMeasurable Z P) : Integrable (fun ω => f (Z ω)) P :=
    (integrable_const B).mono' (hL.continuous.measurable.comp_aemeasurable hZ).aestronglyMeasurable
      (ae_of_all _ (fun ω => hb (Z ω)))
  rw [← integral_sub (hI hX) (hI hY)]
  have H := norm_integral_le_of_norm_le (f := fun ω => f (X ω)-f (Y ω)) (hi.const_mul L) (ae_of_all _ (fun ω =>
    (hL.dist_le_mul (X ω) (Y ω)).trans (mul_le_mul_of_nonneg_left (he ω) L.coe_nonneg)))
  rw [integral_const_mul] at H
  exact H

set_option maxHeartbeats 800000 in
theorem tagged_path_test {d N k : ℕ} {T χ R β : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c : Continuum d T χ R} {mode} (sys : Coupling (N := N) P c mode (cutoff N β))
    {ν : Measure (Path d T)} (hind : iIndepFun sys.reference P) (hν : ∀ i, HasLaw (sys.reference i) ν P)
    {C : ℝ} (hM : MomentBound 1 (rate d β) C P N (fun ω => trajectoryError (fun i => sys.particle i ω) (fun i => sys.reference i ω)))
    (j : Fin k ↪ Fin N) (f : (Fin k → Path d T) → ℝ)
    {L : ℝ≥0} (hL : LipschitzWith L f) {B : ℝ} (hB : ∀ z, |f z| ≤ B) :
    |(∫ ω,f (fun l => sys.particle (j l) ω) ∂P)-(∫ z,f z ∂Measure.pi (fun _ : Fin k => ν))| ≤
      L*(C*(N:ℝ)^(-rate d β)) := by
  let e (ω : Ω) := trajectoryError (fun i => sys.particle i ω) (fun i => sys.reference i ω)
  have hi : Integrable e P := by simpa only [Real.rpow_one] using hM.1
  have hm : (∫ ω,e ω ∂P) ≤ C*(N:ℝ)^(-rate d β) := by simpa only [Real.rpow_one,div_one] using hM.2
  let X (ω : Ω) (l : Fin k) := sys.particle (j l) ω
  let Y (ω : Ω) (l : Fin k) := sys.reference (j l) ω
  have hX : AEMeasurable X P := .of_eval (fun l => sys.particle_meas (j l))
  have hY : AEMeasurable Y P := .of_eval (fun l => sys.reference_meas (j l))
  have hd (ω : Ω) : dist (X ω) (Y ω) ≤ e ω :=
    tagged_path_distance (fun i => sys.particle i ω) (fun i => sys.reference i ω) j
  have H := expectation_distance hX hY f hL hB hd hi
  have hl : HasLaw (fun ω (l : Fin k) => sys.reference (j l) ω) (Measure.pi (fun _ : Fin k => ν)) P :=
    (iIndepFun.precomp (g := fun l => j l) j.injective hind).hasLaw_pi (fun l => hν (j l))
  have htest : (∫ ω,f (Y ω) ∂P) = ∫ z,f z ∂Measure.pi (fun _ : Fin k => ν) :=
    hl.integral_comp (f := f) hL.continuous.aestronglyMeasurable
  rw [htest] at H
  exact H.trans (mul_le_mul_of_nonneg_left hm L.coe_nonneg)

/-- Quantitative part of Corollary 1.2 on path space. The constant is exactly
the first-moment constant from (1.10), independently of the number of selected tags. -/
theorem path_chaos_bound {d : ℕ} {T χ R β : ℝ} (hd : 2 ≤ d) (hT : 0 < T) (hχ : 0 < χ) (hβ : 0 < β)
    (hcut : β < 1/((d:ℝ)+1)) :
    ∃ C : ℝ, 0<C ∧ ∀ (c : Continuum d T χ R), ∃ ν : Measure (Path d T), IsProbabilityMeasure ν ∧
      ∀ {N k Ω} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {mode}
        (sys : Coupling (N := N) P c mode (cutoff N β)) (_ : 2 ≤ N),
        (∀ i, HasLaw (sys.reference i) ν P) ∧ ∀ (j : Fin k ↪ Fin N) (f : (Fin k → Path d T) → ℝ),
          LipschitzWith 1 f → (∀ z, |f z| ≤ 1) →
          |(∫ ω,f (fun l => sys.particle (j l) ω) ∂P)-(∫ z,f z ∂Measure.pi (fun _ : Fin k => ν))| ≤
            C*(N:ℝ)^(-rate d β) := by
  obtain ⟨C,hC,H⟩ := uniform_trajectory_moments d hd T χ R β hT hχ hβ hcut 1 le_rfl
  refine ⟨C,hC,fun c => ?_⟩
  obtain ⟨ν,hν,hY⟩ := reference_iid_law hT.le c
  refine ⟨ν,hν,?_⟩
  intro N k Ω _ P _ mode sys hN
  obtain ⟨hind,hl⟩ := hY sys
  refine ⟨hl,?_⟩
  intro j f hf hsize
  simpa only [NNReal.coe_one,one_mul] using tagged_path_test sys hind hl (H N hN mode c Ω P sys) j f hf hsize

/-- The weak topology on probability measures, for families whose sizes tend to
infinity. Labels and underlying probability spaces may vary with the index. -/
theorem tagged_weak_convergence {d k : ℕ} {T χ R β : ℝ} (hd : 2 ≤ d) (hT : 0 < T) (hχ : 0 < χ) (hβ : 0 < β)
    (hcut : β < 1/((d:ℝ)+1)) (c : Continuum d T χ R) :
    ∃ ν : ProbabilityMeasure (Path d T), ∀ (N : ℕ → ℕ) (_ : Tendsto N atTop atTop)
      (_ : ∀ n, 2 ≤ N n) (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)]
      (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)] (mode : ℕ → Convention)
      (sys : ∀ n, Coupling (N := N n) (P n) c (mode n) (cutoff (N n) β)) (j : ∀ n, Fin k ↪ Fin (N n)),
      Tendsto (β := ProbabilityMeasure (Fin k → Path d T)) (fun n => (⟨(P n).map (fun ω l => (sys n).particle (j n l) ω),
        (hasLaw_map (P := P n) (AEMeasurable.of_eval (fun l => (sys n).particle_meas (j n l)))).isProbabilityMeasure_iff.mp
          inferInstance⟩ : ProbabilityMeasure (Fin k → Path d T))) atTop
        (nhds (X := ProbabilityMeasure (Fin k → Path d T)) (Measure.pi (fun _ : Fin k => (ν : Measure (Path d T)))).toProbabilityMeasure) := by
  obtain ⟨ν,hν,hY⟩ := reference_iid_law hT.le c
  refine ⟨⟨ν,hν⟩,?_⟩
  intro N hlim hN Ω _ P _ mode sys j
  obtain ⟨C,_hC,H⟩ := uniform_trajectory_moments d hd T χ R β hT hχ hβ hcut 1 le_rfl
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f ⟨B,hB⟩ ⟨L,hL⟩
  have hb (z : Fin k → Path d T) : |f z| ≤ B+|f 0| := by
    have h := abs_add_le (f z-f 0) (f 0)
    rw [sub_add_cancel] at h
    exact h.trans (add_le_add (hB z 0) le_rfl)
  have hr := cutoff_rate_pos hβ hcut
  have hscale : Tendsto (fun n => ((N n:ℕ):ℝ)^(-rate d β)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hr).comp (tendsto_natCast_atTop_atTop.comp hlim)
  have hbound := (hscale.const_mul C).const_mul (L:ℝ)
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ (by simpa using hbound)
  intro n
  have hm : AEMeasurable (fun ω l => (sys n).particle (j n l) ω) (P n) := .of_eval (fun l => (sys n).particle_meas _)
  change |(∫ z,f z ∂(P n).map _)-(∫ z,f z ∂Measure.pi (fun _ : Fin k => ν))| ≤ _
  rw [integral_map hm hL.continuous.aestronglyMeasurable]
  obtain ⟨hind,hl⟩ := hY (sys n)
  exact tagged_path_test (sys n) hind hl (H (N n) (hN n) (mode n) c (Ω n) (P n) (sys n)) (j n) f hL hb

end ParabolicKS
