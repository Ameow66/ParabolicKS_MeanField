module

public import ParabolicKS.PhaseRemainder
public import ParabolicKS.WeightedQuadrature

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology ENNReal NNReal

namespace ParabolicKS

/-- Refinement by four makes both the time step and its square root geometric. -/
def meshCells (m : ℕ) := (2^m)^2

theorem meshCells_pos (m : ℕ) : 0 < meshCells m := by unfold meshCells; positivity

theorem meshCells_tendsto : Tendsto meshCells atTop atTop := by
  apply StrictMono.tendsto_atTop
  apply strictMono_nat_of_lt_succ
  intro m
  dsimp only [meshCells]
  rw [pow_succ (2:ℕ) m]
  nlinarith [show 0 < (2:ℕ)^m by positivity]

theorem inv_sqrt_mesh (m : ℕ) : (meshCells m:ℝ) * ((1/2:ℝ)^m)^2 = 1 := by
  simp only [meshCells,Nat.cast_pow,Nat.cast_ofNat,one_div,inv_pow]
  field_simp

private theorem ae_zero_of_geometric_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : ℕ → Ω → ℝ} (hi : ∀ m, Integrable (F m) P) (hpos : ∀ m ω, 0 ≤ F m ω)
    {K : ℝ} (hb : ∀ m, (∫ ω, F m ω ∂P) ≤ K*(1/2:ℝ)^m) :
    ∀ᵐ ω ∂P, Tendsto (fun m => F m ω) atTop (𝓝 0) := by
  have hs : Summable (fun m => ∫ ω, F m ω ∂P) := Summable.of_nonneg_of_le
    (fun m => integral_nonneg (hpos m)) hb
    ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).mul_left K)
  have he (m : ℕ) : (∫⁻ ω, ‖F m ω‖ₑ ∂P) = ENNReal.ofReal (∫ ω, F m ω ∂P) := by
    simp_rw [Real.eNorm_eq_ofReal (hpos m _)]
    exact (ofReal_integral_eq_lintegral_ofReal (hi m) (ae_of_all _ (hpos m))).symm
  have htot : (∫⁻ ω, ∑' m, ‖F m ω‖ₑ ∂P) < ∞ := by
    rw [lintegral_tsum (fun m => (hi m).aemeasurable.eNorm)]
    simpa only [he] using hs.tsum_ofReal_lt_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum (fun m => (hi m).aemeasurable.eNorm)) htot.ne]
    with ω hω
  have hsω := (tsum_eNorm_ne_top_iff_summable_norm (f := fun m => F m ω)).1 hω.ne
  simpa only [Real.norm_eq_abs,abs_of_nonneg (hpos _ _)] using hsω.tendsto_atTop_zero

theorem quadratic_error_ae_zero {d N T χ R ε Ω} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : Continuum d T χ R} {mode} (sys : Coupling (N := N) P c mode ε)
    (hd : 2 ≤ d) (hN : 2 ≤ N) (hχ : 0 ≤ χ) (hε : 0 < ε) (i : Fin N) (ζ : Space d) (t : Time T)
    {f : Space d → ℝ} (hf : Measurable f) (hf1 : ∀ x, |f x| ≤ 1) (k : ℕ → ℕ)
    (hk : ∀ m, k m ≤ meshCells m) : ∀ᵐ ω ∂P, Tendsto
      (fun m => quadraticMeshSum sys i ζ (uniformNode t (meshCells m)) f (k m) ω) atTop (𝓝 0) := by
  let F m := quadraticMeshSum sys i ζ (uniformNode t (meshCells m)) f (k m)
  let C := (2*(∫ z : ℝ, |z|^4 ∂gaussianReal 0 1)+2)*(‖ζ‖^2*t.val)^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hlim := ae_zero_of_geometric_mean (F := fun m ω => (F m ω)^2)
    (fun m => (quadraticMeshSum_L2 sys hd hN hχ hε i ζ _ (uniformNode_monotone t _) hf hf1 (k m)).1)
    (fun _ _ => sq_nonneg _) (K := C) (fun m => by
      refine (uniform_quadratic_error sys hd hN hχ hε i ζ t hf hf1 (meshCells_pos m) (hk m)).trans ?_
      change C/(meshCells m:ℝ) ≤ C*(1/2:ℝ)^m
      have hn : (0:ℝ) < meshCells m := by exact_mod_cast meshCells_pos m
      have he : C/(meshCells m:ℝ) = C*((1/2:ℝ)^m)^2 := by
        apply (div_eq_iff hn.ne').2
        linear_combination -C*(inv_sqrt_mesh m)
      rw [he]
      apply mul_le_mul_of_nonneg_left _ hC
      nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) m,
        pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1) (n := m),
        mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) m)
          (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num : (1/2:ℝ) ≤ 1) (n := m)))])
  filter_upwards [hlim] with ω hω
  have h := (continuous_sqrt.tendsto (0:ℝ)).comp hω
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Function.comp_def,sqrt_sq_eq_abs,sqrt_zero,Real.norm_eq_abs] using h

theorem taylor_majorant_ae_zero {d N T Ω} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ρ₀} (D : Drivers d N P ρ₀) (i : Fin N) (ζ : Space d) (t : Time T)
    {B : ℝ} (hB : 0 ≤ B) :
    ∀ᵐ ω ∂P, Tendsto (fun m =>
      let n := meshCells m
      let u := uniformNode t n
      ∑ l ∈ Finset.range n, taylorMajorant D i ζ (u l).val.toNNReal (u (l+1)).val.toNNReal B (t.val/n) ω)
      atTop (𝓝 0) := by
  let A := ‖ζ‖*sqrt t.val
  let b := B*t.val
  let c₁ := ∫ z : ℝ, |z| ∂gaussianReal 0 1
  let c₃ := ∫ z : ℝ, |z|^3 ∂gaussianReal 0 1
  let K := 8*A^3*c₃+b^3+2*A*c₁*b+b^2
  have hb : 0 ≤ b := mul_nonneg hB t.prop.1
  apply ae_zero_of_geometric_mean (K := K)
  · intro m
    exact (taylorMajorant_uniform_mean D i ζ t (le_refl (meshCells m)) B).1
  · intro m ω
    apply Finset.sum_nonneg
    intro l _
    dsimp only [taylorMajorant]
    positivity [t.prop.1]
  · intro m
    let q := (1/2:ℝ)^m
    have hq : 0 < q := by dsimp [q]; positivity
    have hq1 : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num) 
    have hn : (0:ℝ) < meshCells m := by exact_mod_cast meshCells_pos m
    have hscale : (meshCells m:ℝ)*q^2 = 1 := inv_sqrt_mesh m
    have hh : t.val/(meshCells m:ℝ) = t.val*q^2 := by
      apply (div_eq_iff hn.ne').2
      linear_combination -t.val*hscale
    have hs : sqrt (t.val/(meshCells m:ℝ)) = sqrt t.val*q := by
      rw [hh,sqrt_mul t.prop.1,sqrt_sq hq.le]
    have hcells : (meshCells m:ℝ) = (q^2)⁻¹ := by
      field_simp [hq.ne']
      exact hscale
    rw [(taylorMajorant_uniform_mean D i ζ t (le_refl (meshCells m)) B).2]
    rw [hs,hh,hcells]
    calc
      _ = 8*A^3*c₃*q+b^3*q^4+2*A*c₁*b*q+b^2*q^2 := by
        dsimp only [A,b,c₁,c₃]
        field_simp [hq.ne']
      _ ≤ K*q := by
        have h4 : q^4 ≤ q := by simpa using pow_le_pow_of_le_one hq.le hq1 (by decide : 1 ≤ 4)
        have h2 : q^2 ≤ q := by simpa using pow_le_pow_of_le_one hq.le hq1 (by decide : 1 ≤ 2)
        dsimp only [K]
        nlinarith only [mul_le_mul_of_nonneg_left h4 (pow_nonneg hb 3),
          mul_le_mul_of_nonneg_left h2 (sq_nonneg b)]

end ParabolicKS
