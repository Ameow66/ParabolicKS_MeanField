module

public import ParabolicKS.FourierMesh
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace ParabolicKS

/-- Layer cake in the units of the standard deviation. An exponential tail suffices
for every positive real moment; only the moment order enters the constant. -/
theorem moment_of_exponential_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hY : AEMeasurable Y P) (hpos : ∀ ω, 0 ≤ Y ω) {C : ℝ} (hC : 0 ≤ C)
    (htail : ∀ t > (0:ℝ), P {ω | t ≤ Y ω} ≤ ENNReal.ofReal (C*exp (-t)))
    {p : ℝ} (hp : 0 < p) :
    Integrable (fun ω => (Y ω)^p) P ∧ ∫ ω, (Y ω)^p ∂P ≤ C*p*Gamma p := by
  let g (t : ℝ) := p*t^(p-1)
  have hg (t : ℝ) (ht : 0 < t) : 0 ≤ g t := mul_nonneg hp.le (rpow_nonneg ht.le _)
  have hga := (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all volume hg)
  have hgI (t : ℝ) (_ht : 0 < t) : IntervalIntegrable g volume 0 t :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p-1)).const_mul p
  have hprim (y : ℝ) : (∫ t in (0:ℝ)..y, g t) = y^p := by
    rw [show g = fun t : ℝ => p*t^(p-1) from rfl,intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1 < p-1)),sub_add_cancel,Real.zero_rpow hp.ne',sub_zero]
    field_simp
  have h := lintegral_comp_eq_lintegral_meas_le_mul P (ae_of_all _ hpos) hY hgI hga
  simp_rw [hprim] at h
  let B (t : ℝ) := (C*p)*(exp (-t)*t^(p-1))
  have hB := (Real.GammaIntegral_convergent hp).const_mul (C*p)
  have hBpos : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ B t :=
    (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht =>
      mul_nonneg (mul_nonneg hC hp.le) (mul_nonneg (exp_pos _).le (rpow_nonneg (le_of_lt ht) _)))
  have hI : (∫⁻ ω, ENNReal.ofReal ((Y ω)^p) ∂P) ≤ ENNReal.ofReal (C*p*Gamma p) := by
    rw [h]
    calc
      _ ≤ ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (B t) := by
        apply lintegral_mono_ae
        refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
        calc
          _ ≤ ENNReal.ofReal (C*exp (-t))*ENNReal.ofReal (g t) := by
            gcongr; exact htail t ht
          _ = _ := by
            rw [← ENNReal.ofReal_mul (mul_nonneg hC (exp_pos _).le)]
            congr 1
            dsimp [B,g]
            ring
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hB hBpos]
        simp only [integral_const_mul,Real.Gamma_eq_integral hp]
  have hYp := ae_of_all P (fun ω => rpow_nonneg (hpos ω) p)
  have hi : Integrable (fun ω => (Y ω)^p) P :=
    ⟨(hY.pow_const p).aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hYp).2
      (hI.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hYp] at hI
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hC hp.le) (Real.Gamma_pos_of_pos hp).le)).1 hI

def meshAbsMax {Ω : Type*} (M : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ((Finset.range (n+1)).sup (fun j => ‖M j ω‖₊) : ℝ≥0)

theorem meshAbsMax_ge_iff {Ω : Type*} (M : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) {a : ℝ} (ha : 0 < a) :
    a ≤ meshAbsMax M n ω ↔ ∃ k ≤ n, a ≤ |M k ω| := by
  let A : ℝ≥0 := ⟨a,ha.le⟩
  change A ≤ (Finset.range (n+1)).sup (fun j => ‖M j ω‖₊) ↔ _
  rw [Finset.le_sup_iff (show 0 < A from ha)]
  simp only [Finset.mem_range,Nat.lt_succ_iff]
  rfl

theorem aemeasurable_meshAbsMax {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℕ → Ω → ℝ} (hM : ∀ j, AEMeasurable (M j) P) (n : ℕ) :
    AEMeasurable (meshAbsMax M n) P := by
  unfold meshAbsMax
  fun_prop

theorem physical_mesh_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d N T χ R ε} {c : Continuum d T χ R} {mode} (hd : 2 ≤ d) (hN : 2 ≤ N)
    (hχ : 0 ≤ χ) (hε : 0 < ε) (sys : Coupling (N := N) P c mode ε)
    (u : ℕ → Time T) (hu : Monotone u) (hu0 : (u 0).val = 0)
    (ζ : Space d) {m : Space d → ℝ} (hm : Measurable m) (hm1 : ∀ x, |m x| ≤ 1)
    (n : ℕ) {σ : ℝ} (hσ : 0 < σ) (hvar : (‖ζ‖^2/N)*T ≤ σ^2) {p : ℝ} (hp : 0 < p) :
    let M := phaseSum sys u ζ m
    Integrable (fun ω => (meshAbsMax M n ω / σ)^p) P ∧
      (∫ ω, (meshAbsMax M n ω / σ)^p ∂P) ≤ (2*exp (1/2))*p*Gamma p := by
  let M := phaseSum sys u ζ m
  apply moment_of_exponential_tail ((aemeasurable_meshAbsMax (aemeasurable_phaseSum sys u ζ hm) n).div_const σ)
    (fun ω => div_nonneg (NNReal.coe_nonneg _) hσ.le) (by positivity) _ hp
  intro t ht
  have hset : {ω | t ≤ meshAbsMax M n ω/σ} = {ω | ∃ k ≤ n, t*σ ≤ |M k ω|} := by
    ext ω
    exact (le_div_iff₀ hσ).trans (meshAbsMax_ge_iff M n ω (mul_pos ht hσ))
  rw [hset]
  refine (physical_phaseSum_tail hd hN hχ hε sys u hu hu0 ζ hm hm1 (inv_nonneg.mpr hσ.le) (t*σ) n).trans ?_
  rw [show 2*exp (1/2)*exp (-t) = 2*exp (1/2-t) by rw [Real.exp_sub,Real.exp_neg]; ring,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
  gcongr
  apply ENNReal.ofReal_le_ofReal
  apply exp_le_exp.mpr
  have hN' : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  field_simp [hσ.ne',hN'.ne'] at hvar ⊢
  nlinarith

end ParabolicKS
