module

public import ParabolicKS.BrownianLag
public import ParabolicKS.DiagonalOccupation

@[expose] public section
noncomputable section
open Real MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace ParabolicKS

/-- Appendix A. The unsigned integral is infinite on every left neighbourhood
of almost every positive observation time, almost surely. The drift may depend
on the Brownian path and only needs to be time integrable on almost every path. -/
theorem diagonal_time_singularity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd : 2≤d) {T decay : ℝ} (hT : 0<T) (hdecay : 0≤decay)
    (B : Fin d → ℝ≥0 → Ω → ℝ) (hb : ∀ k, IsBrownianReal (B k) P)
    (hind : iIndepFun (fun k ω t => B k t ω) P)
    (X : Ω → Path d T) (a : Ω → ℝ → Space d)
    (hX : ∀ᵐ ω ∂P, IntegrableOn (a ω) (Icc 0 T) ∧ ∀ t : Time T,
      X ω t = atTime (X ω) 0 + sqrt 2 • (WithLp.toLp 2 (fun k => B k t.val.toNNReal ω) : Space d) +
        ∫ r in (0:ℝ)..t.val, a ω r) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ∀ η ∈ Ioc 0 t,
      (∫⁻ u in Ioc 0 η, ENNReal.ofReal (exp (-decay*u)*‖gradHeat d u
        (atTime (X ω) t-atTime (X ω) (t-u))‖)) = ⊤ := by
  obtain ⟨Z,hZ,he⟩ := brownian_on_window B hb hT.le
  have ho := brownian_annular_occupation hZ hT.le (lagGaussian d) (lagGaussian_zero (by omega))
    (fun _ ht _ hu => normalizedLag_law B hb hind he ht hu)
  filter_upwards [hX,he,ho] with ω hx hz ho'
  have hi : IntervalIntegrable (a ω) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 (hx.1.mono_set Ioc_subset_Icc_self)
  filter_upwards [ae_restrict_of_ae hi.ae_hasDerivAt_integral,ho',
    ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t hder hocc ht η hη
  have ht' : t∈Icc 0 T := ⟨ht.1.le,ht.2⟩
  rw [uIcc_of_le hT.le] at hder
  have heq (r : ℝ) (hr : r∈Icc 0 T) : atTime (X ω) r= atTime (X ω) 0+atTime (Z ω) r+∫ q in (0:ℝ)..r,a ω q := by
    have h₁ : atTime (X ω) r=X ω ⟨r,hr⟩ := dite_eq_left hr
    have h₂ : atTime (Z ω) r=Z ω ⟨r,hr⟩ := dite_eq_left hr
    rw [h₁,h₂,hx.2,hz]
  have hpert (δ : ℝ) (hδ : 0<δ) : ∃ b : ℝ, 0<b ∧ ∀ u∈Ioc 0 (min b t),
      ‖normalizedLag (X ω) t u-normalizedLag (Z ω) t u‖ ≤ δ := by
    obtain ⟨b,hb',H⟩ := drift_lag_small (hder ht' 0 ⟨le_rfl,hT.le⟩) hδ
    refine ⟨b,hb',?_⟩
    intro u hu
    have hs : t-u∈Icc 0 T := ⟨sub_nonneg.mpr (hu.2.trans (min_le_right _ _)),by linarith [ht.2,hu.1]⟩
    unfold normalizedLag
    rw [← smul_sub,heq _ ht',heq _ hs]
    have halg (w x y v z : Space d) : (w+x+y-(w+v+z))-(x-v)=y-z := by abel
    rw [halg]
    exact H u ⟨hu.1,hu.2.trans (min_le_left _ _)⟩
  by_contra hf
  have hout := finite_diagonal_forces_outside (X ω) (Z ω) hd ht hdecay hη.1 hpert hf
  simp only [(hout _).liminf_eq,ciInf_const] at hocc
  exact one_ne_zero hocc

end ParabolicKS
