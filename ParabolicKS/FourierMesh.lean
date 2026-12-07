module

public import ParabolicKS.AdaptedPaths
public import ParabolicKS.MeshMaximum

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

namespace ParabolicKS

private def clipTime (s u : ℝ≥0) : Time (s:ℝ) :=
  ⟨min (u:ℝ) (s:ℝ),le_min u.coe_nonneg s.coe_nonneg,min_le_right _ _⟩

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {d N T χ R ε} {c : Continuum d T χ R} {mode : Convention}

/-- Left-endpoint sum for a real Fourier component. The factor 1/N multiplies every
particle, and the Brownian covariance of its projected increment is the time step times |ζ|². -/
def phaseSum (sys : Coupling (N := N) P c mode ε) (u : ℕ → Time T) (ζ : Space d)
    (m : Space d → ℝ) (k : ℕ) (ω : Ω) :=
  ∑ l ∈ Finset.range k, ∑ ik : Fin N × Fin d,
    ((N:ℝ)⁻¹*m (sys.particle ik.1 ω (u l))*ζ ik.2)*
      (sys.drivers.motion ik.1 (u (l+1)).val.toNNReal ω ik.2 -
       sys.drivers.motion ik.1 (u l).val.toNNReal ω ik.2)

private def readPhaseSum (c : Continuum d T χ R) (mode : Convention) (ε : ℝ)
    (u : ℕ → Time T) (ζ : Space d) (m : Space d → ℝ) (s : ℝ≥0) (k : ℕ)
    (X : Fin N → Path d (s:ℝ)) :=
  let t (j : ℕ) := clipTime s (u j).val.toNNReal
  ∑ l ∈ Finset.range k, ∑ ik : Fin N × Fin d,
    ((N:ℝ)⁻¹*m (X ik.1 (t l))*ζ ik.2)*
      (((residual c mode ε X ik.1 (t (l+1))) ik.2 -
        (residual c mode ε X ik.1 (t l)) ik.2)/sqrt 2)

private theorem phaseSum_on_prefix (sys : Coupling (N := N) P c mode ε) (hε : 0 ≤ ε)
    (u : ℕ → Time T) (hu : Monotone u) (ζ : Space d) (m : Space d → ℝ)
    (s : ℝ≥0) (hs : (s:ℝ) ≤ T) :
    ∀ᵐ ω ∂P, ∀ k, (u k).val ≤ s →
      readPhaseSum c mode ε u ζ m s k (fun i => prefixPath hs (sys.particle i ω)) =
        phaseSum sys u ζ m k ω := by
  filter_upwards [particle_residual_prefix sys hε] with ω hω k hk
  have ht (l : ℕ) (hl : l ≤ k) :
      (clipTime s (u l).val.toNNReal).val = (u l).val := by
    change min ((u l).val.toNNReal:ℝ) _ = _
    rw [Real.coe_toNNReal _ (u l).prop.1,min_eq_left ((show (u l).val ≤ (u k).val from hu hl).trans hk)]
  unfold readPhaseSum phaseSum
  apply Finset.sum_congr rfl
  intro l hl
  have hl' : l < k := Finset.mem_range.mp hl
  apply Finset.sum_congr rfl
  intro ik _
  dsimp only
  rw [hω hs,hω hs, ht l hl'.le, ht (l+1) hl']
  have hx : prefixPath hs (sys.particle ik.1 ω) (clipTime s (u l).val.toNNReal) =
      sys.particle ik.1 ω (u l) := by
    apply congrArg (sys.particle ik.1 ω)
    exact Subtype.ext (ht _ hl'.le)
  rw [hx]
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  have hpos : sqrt 2 ≠ 0 := (sqrt_pos.2 (by norm_num)).ne'
  field_simp
  ring

local instance pathMeas' (d : ℕ) (S : ℝ) : MeasurableSpace (Path d S) := borel _
local instance pathBorel' (d : ℕ) (S : ℝ) : BorelSpace (Path d S) := ⟨rfl⟩

private theorem measurable_readPhaseSum (hd : 2 ≤ d) (hN : 2 ≤ N) (hT : 0 ≤ T)
    (hχ : 0 ≤ χ) (hε : 0 < ε) (c : Continuum d T χ R) (mode : Convention)
    (u : ℕ → Time T) (ζ : Space d) {m : Space d → ℝ} (hm : Measurable m) (s : ℝ≥0) (k : ℕ) :
    Measurable (readPhaseSum (N := N) c mode ε u ζ m s k) := by
  have hres (i : Fin N) (t : Time (s:ℝ)) (j : Fin d) :
      Measurable (fun X => (residual c mode ε X i t) j) :=
    ((PiLp.continuous_apply 2 _ j).comp (continuous_residual_path hd hN hT hχ hε c mode i t)).measurable
  have hx (i : Fin N) (t : Time (s:ℝ)) :
      Measurable (fun X : Fin N → Path d (s:ℝ) => m (X i t)) :=
    hm.comp (((continuous_eval_const t).comp (continuous_apply i)).measurable)
  unfold readPhaseSum
  apply Finset.measurable_fun_sum; intro l _
  apply Finset.measurable_fun_sum; intro ik _
  exact (((measurable_const.mul (hx ik.1 _)).mul_const _).mul
    (((hres ik.1 _ ik.2).sub (hres ik.1 _ ik.2)).div_const _))

theorem aemeasurable_phaseSum (sys : Coupling (N := N) P c mode ε)
    (u : ℕ → Time T) (ζ : Space d) {m : Space d → ℝ} (hm : Measurable m) (k : ℕ) :
    AEMeasurable (phaseSum sys u ζ m k) P := by
  have hX (i : Fin N) (t : Time T) : AEMeasurable (fun ω => m (sys.particle i ω t)) P :=
    (hm.comp (continuous_eval_const t).measurable).comp_aemeasurable (sys.particle_meas i)
  have hB (i : Fin N) (k : Fin d) (s : ℝ≥0) := (sys.drivers.brownian i k).aemeasurable s
  unfold phaseSum
  apply Finset.aemeasurable_fun_sum; intro l _
  apply Finset.aemeasurable_fun_sum; intro ik _
  exact (((aemeasurable_const.mul (hX ik.1 _)).mul_const _).mul
    ((hB ik.1 ik.2 _).sub (hB ik.1 ik.2 _)))

/-- Uniform-in-mesh one-sided estimate for Fourier sums of the actual interacting particles.
The dimension, N and frequency occur solely via |ζ|²/N in the Gaussian compensator. -/
theorem physical_phaseSum_max [IsProbabilityMeasure P] (hd : 2 ≤ d) (hN : 2 ≤ N)
    (hχ : 0 ≤ χ) (hε : 0 < ε) (sys : Coupling (N := N) P c mode ε)
    (u : ℕ → Time T) (hu : Monotone u) (hu0 : (u 0).val = 0)
    (ζ : Space d) {m : Space d → ℝ} (hm : Measurable m) (hm1 : ∀ x, |m x| ≤ 1)
    (θ z : ℝ) (n : ℕ) :
    expWeight z * P {ω | ∃ k ≤ n, z ≤ θ*phaseSum sys u ζ m k ω -
        (‖ζ‖^2/N)*(u k).val*θ^2/2} ≤ 1 := by
  classical
  let M := phaseSum sys u ζ m
  let V (j : ℕ) := (‖ζ‖^2/N)*(u j).val*θ^2/2
  apply compensated_mesh_max M V θ z n (aemeasurable_phaseSum sys u ζ hm)
    (by simp [M,phaseSum]) (by simp [V,hu0])
  intro k _
  let s := (u k).val.toNNReal
  let Δ := (u (k+1)).val.toNNReal-s
  have hs : (s:ℝ) = (u k).val := Real.coe_toNNReal _ (u k).prop.1
  have hsT : (s:ℝ) ≤ T := hs ▸ (u k).prop.2
  have hle : s ≤ (u (k+1)).val.toNNReal := Real.toNNReal_le_toNNReal
    (show (u k).val ≤ (u (k+1)).val from hu (Nat.le_succ k))
  have htime : s+Δ = (u (k+1)).val.toNNReal := add_tsub_cancel_of_le hle
  have hΔ : (Δ:ℝ) = (u (k+1)).val-(u k).val := by
    dsimp only [Δ]
    rw [NNReal.coe_sub hle,hs,Real.coe_toNNReal _ (u (k+1)).prop.1]
  let t : Time (s:ℝ) := ⟨s,s.coe_nonneg,le_rfl⟩
  let X := fun ω i => prefixPath hsT (sys.particle i ω)
  let phase (Y : Fin N → Path d (s:ℝ)) (i : Fin N) := m (Y i t)
  have hp : Measurable phase := .of_eval fun i => hm.comp
    (((continuous_eval_const t).comp (continuous_apply i)).measurable)
  let Z (l : ℕ) (ω : Ω) := expWeight (θ*M l ω - V l)
  let readZ (l : ℕ) (Y : Fin N → Path d (s:ℝ)) :=
    expWeight (θ*readPhaseSum c mode ε u ζ m s l Y - V l)
  let A := belowBarrier Z (expWeight z) k
  let W := (belowBarrier readZ (expWeight z) k).indicator (readZ k)
  have hmZ (l : ℕ) : Measurable (readZ l) :=
    (measurable_const.mul (measurable_readPhaseSum hd hN (s.coe_nonneg.trans hsT)
      hχ hε c mode u ζ hm s l) |>.sub_const _ |>.exp).ennreal_ofReal
  have hmW : Measurable W := (hmZ _).indicator (measurableSet_belowBarrier hmZ _ _)
  have hW : (fun ω => W (X ω)) =ᵐ[P] A.indicator (Z k) := by
    filter_upwards [phaseSum_on_prefix sys hε.le u hu ζ m s hsT] with ω hω
    have he (j : ℕ) (hj : j ≤ k) : readZ j (X ω) = Z j ω := by
      dsimp only [readZ,Z,M,X]
      rw [hω j (hs.symm ▸ (show (u j).val ≤ (u k).val from hu hj))]
    have hmem : X ω ∈ belowBarrier readZ (expWeight z) k ↔ ω ∈ A :=
      forall₂_congr fun j hj => by rw [he j hj]
    by_cases h : ω ∈ A
    · simpa only [W,indicator_of_mem (hmem.mpr h),indicator_of_mem h] using he k le_rfl
    · simp [W,h,show X ω ∉ belowBarrier readZ (expWeight z) k from fun hx => h (hmem.mp hx)]
  let D (ω : Ω) := ∑ ik : Fin N × Fin d, ((N:ℝ)⁻¹*phase (X ω) ik.1*ζ ik.2)*
    (sys.drivers.motion ik.1 (s+Δ) ω ik.2 - sys.drivers.motion ik.1 s ω ik.2)
  have hD (ω : Ω) : D ω = M (k+1) ω-M k ω := by
    simp only [M,phaseSum,Finset.sum_range_succ,add_sub_cancel_left,D,htime]
    apply Finset.sum_congr rfl
    intro ik _
    have hx : X ω ik.1 t = sys.particle ik.1 ω (u k) :=
      congrArg (sys.particle ik.1 ω) (Subtype.ext hs)
    simp only [phase,hx,s]
  have hcomp : (‖ζ‖^2/N)*(Δ:ℝ)*θ^2/2 = V (k+1)-V k := by rw [hΔ]; dsimp [V]; ring
  have h := physical_fourier_mesh_step hd hN hχ hε sys s Δ hsT ζ phase hp
    (fun Y j => hm1 (Y j t)) W hmW θ
  change (∫⁻ ω, W (X ω)*expWeight (θ*D ω) ∂P) ≤ (∫⁻ ω, W (X ω) ∂P)*expWeight _ at h
  rw [hcomp,lintegral_congr_ae hW] at h
  apply le_trans _ h
  apply le_of_eq
  apply lintegral_congr_ae
  filter_upwards [hW] with ω hw
  simp only [hD,hw]
  rfl

/-- Two-sided tail, independent of the number and spacing of the time nodes. -/
theorem physical_phaseSum_tail [IsProbabilityMeasure P] (hd : 2 ≤ d) (hN : 2 ≤ N)
    (hχ : 0 ≤ χ) (hε : 0 < ε) (sys : Coupling (N := N) P c mode ε)
    (u : ℕ → Time T) (hu : Monotone u) (hu0 : (u 0).val = 0)
    (ζ : Space d) {m : Space d → ℝ} (hm : Measurable m) (hm1 : ∀ x, |m x| ≤ 1)
    {θ : ℝ} (hθ : 0 ≤ θ) (a : ℝ) (n : ℕ) :
    P {ω | ∃ k ≤ n, a ≤ |phaseSum sys u ζ m k ω|} ≤
      2*expWeight ((‖ζ‖^2/N)*T*θ^2/2 - θ*a) := by
  let M := phaseSum sys u ζ m
  let V := (‖ζ‖^2/N)*T*θ^2/2
  let z := θ*a-V
  have hv (k : ℕ) : (‖ζ‖^2/N)*(u k).val*θ^2/2 ≤ V := by
    dsimp [V]
    gcongr
    exact (u k).prop.2
  have hcomp (b : ℝ) (hb : b^2 = θ^2) :
      P {ω | ∃ k ≤ n, θ*a ≤ b*M k ω} ≤ expWeight (-z) := by
    have h := physical_phaseSum_max hd hN hχ hε sys u hu hu0 ζ hm hm1 b z n
    rw [hb] at h
    have hset : {ω | ∃ k ≤ n, θ*a ≤ b*M k ω} ⊆
        {ω | ∃ k ≤ n, z ≤ b*phaseSum sys u ζ m k ω-(‖ζ‖^2/N)*(u k).val*θ^2/2} := by
      rintro ω ⟨k,hk,hval⟩
      exact ⟨k,hk,sub_le_sub hval (hv k)⟩
    have hh : expWeight z*P {ω | ∃ k ≤ n, θ*a ≤ b*M k ω} ≤ 1 :=
      (mul_le_mul_of_nonneg_left (measure_mono hset) zero_le).trans h
    calc
      _ = expWeight (-z)*(expWeight z*P {ω | ∃ k ≤ n, θ*a ≤ b*M k ω}) := by
        rw [← mul_assoc,← expWeight_add,neg_add_cancel,expWeight_zero,one_mul]
      _ ≤ expWeight (-z)*1 := by gcongr
      _ = _ := mul_one _
  let A := {ω | ∃ k ≤ n, θ*a ≤ θ*M k ω}
  let B := {ω | ∃ k ≤ n, θ*a ≤ (-θ)*M k ω}
  have hset : {ω | ∃ k ≤ n, a ≤ |M k ω|} ⊆ A ∪ B := by
    rintro ω ⟨k,hk,h⟩
    by_cases hpos : 0 ≤ M k ω
    · rw [abs_of_nonneg hpos] at h
      exact Or.inl ⟨k,hk,mul_le_mul_of_nonneg_left h hθ⟩
    · rw [abs_of_neg (lt_of_not_ge hpos)] at h
      exact Or.inr ⟨k,hk,by simpa only [mul_neg,neg_mul] using mul_le_mul_of_nonneg_left h hθ⟩
  calc
    _ ≤ P A+P B := (measure_mono hset).trans (measure_union_le _ _)
    _ ≤ expWeight (-z)+expWeight (-z) := add_le_add (hcomp θ rfl) (hcomp (-θ) (neg_sq _))
    _ = _ := by rw [← two_mul,show -z = V-θ*a by dsimp [z]; ring]

end
end ParabolicKS
