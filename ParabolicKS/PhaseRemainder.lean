module

public import ParabolicKS.PhaseExpansion
public import ParabolicKS.UniformMesh

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

namespace ParabolicKS

/-- Local Taylor error for one projected Brownian increment g and an integrated drift b. -/
def phaseRemainder (x g b : ℝ) :=
  cos (x+(sqrt 2*g+b))-cos x+sin x*(sqrt 2*g+b)+cos x*g^2

theorem phaseRemainder_bound (x g b : ℝ) {a : ℝ} (hb : |b| ≤ a) :
    |phaseRemainder x g b| ≤ 8*|g|^3 + a^3 + 2*|g| * a+a^2 := by
  have ha := (abs_nonneg b).trans hb
  have hs := sqrt_nonneg (2:ℝ)
  have hs2 : sqrt (2:ℝ) ≤ 2 := by nlinarith [sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]
  have h := cosine_split_remainder x (sqrt 2*g) b
  have he : cos x*(sqrt 2*g)^2/2 = cos x*g^2 := by rw [mul_pow,sq_sqrt (by norm_num)]; ring
  rw [he,abs_mul,abs_of_nonneg hs] at h
  have hcross := mul_le_mul hs2 le_rfl (abs_nonneg g) (by norm_num : 0 ≤ (2:ℝ))
  have htri := (abs_add_le (sqrt 2*g) b).trans (add_le_add (by simpa [abs_mul,abs_of_nonneg hs] using hcross) hb)
  have hcub := pow_le_pow_left₀ (abs_nonneg _) htri 3
  have hsquare := pow_le_pow_left₀ (abs_nonneg b) hb 2
  rw [sq_abs] at hsquare
  have hab := mul_le_mul hcross hb (abs_nonneg b) (by positivity)
  have hmix : (2*|g|+a)^3 ≤ 4*((2*|g|)^3+a^3) := by
    nlinarith only [mul_nonneg (sq_nonneg (2*|g|-a)) (show 0 ≤ 2*|g|+a by positivity)]
  exact h.trans (by nlinarith [abs_nonneg g,pow_nonneg (abs_nonneg g) 3,pow_nonneg ha 3,sq_nonneg a])

/-- Discrete identity before taking a mesh limit. The linear noise, centered quadratic
noise, deterministic heat term and drift contribution are kept distinct. -/
theorem cosine_grid_decomposition (x g b v : ℕ → ℝ) (n : ℕ)
    (hx : ∀ l < n, x (l+1) = x l+(sqrt 2*g l+b l)) :
    cos (x n)-cos (x 0) +
      (∑ l ∈ Finset.range n, (sin (x l)*b l+cos (x l)*v l)) +
      sqrt 2*(∑ l ∈ Finset.range n, sin (x l)*g l) =
      (∑ l ∈ Finset.range n, phaseRemainder (x l) (g l) (b l)) -
      ∑ l ∈ Finset.range n, cos (x l)*((g l)^2-v l) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (fun l hl => hx l (by omega))
    simp only [Finset.sum_range_succ]
    rw [hx n (Nat.lt_succ_self _)]
    dsimp only [phaseRemainder] at h ⊢
    linear_combination h

private theorem projected_uniform_abs_moment {d N T Ω} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ρ₀} (D : Drivers d N P ρ₀) (i : Fin N) (ζ : Space d) (t : Time T)
    {n l : ℕ} (hl : l < n) (p : ℕ) :
    let a := (uniformNode t n l).val.toNNReal
    let b := (uniformNode t n (l+1)).val.toNNReal
    Integrable (fun ω => |projectedIncrement D i ζ a b ω|^p) P ∧
      (∫ ω, |projectedIncrement D i ζ a b ω|^p ∂P) =
        (‖ζ‖*sqrt (t.val/n))^p*(∫ z : ℝ, |z|^p ∂gaussianReal 0 1) := by
  let u := uniformNode t n
  let a := (u l).val.toNNReal
  let b := (u (l+1)).val.toNNReal
  have h := gaussian_abs_moment (projectedIncrement_law D i ζ a b) p
  have hab : (b:ℝ)-(a:ℝ) = t.val/n := by
    rw [show (b:ℝ) = (u (l+1)).val from Real.coe_toNNReal _ (u _).prop.1,
      show (a:ℝ) = (u l).val from Real.coe_toNNReal _ (u _).prop.1]
    exact uniformNode_step t hl
  have he : sqrt ((squaredWeight ‖ζ‖*nndist (b:ℝ) (a:ℝ) : ℝ≥0):ℝ) = ‖ζ‖*sqrt (t.val/n) := by
    rw [NNReal.coe_mul,coe_nndist,Real.dist_eq,hab,abs_of_nonneg (div_nonneg t.prop.1 (Nat.cast_nonneg _)),
      Real.sqrt_mul (NNReal.coe_nonneg _)]
    change sqrt (‖ζ‖^2)*_ = _
    rw [sqrt_sq (norm_nonneg _)]
  exact ⟨h.1,h.2.trans (by rw [he])⟩

/-- A source-independent integrable majorant for the sum of absolute Taylor errors.
Here B bounds the scalar drift, and h is the physical time step. -/
def taylorMajorant {d N Ω} [MeasurableSpace Ω] {P : Measure Ω} {ρ₀}
    (D : Drivers d N P ρ₀) (i : Fin N) (ζ : Space d) (s t : ℝ≥0) (B h : ℝ) (ω : Ω) :=
  let g := projectedIncrement D i ζ s t ω
  8*|g|^3+(B*h)^3+2*|g| * (B*h)+(B*h)^2

theorem taylorMajorant_uniform_mean {d N T Ω} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ρ₀} (D : Drivers d N P ρ₀) (i : Fin N) (ζ : Space d)
    (t : Time T) {n k : ℕ} (hk : k ≤ n) (B : ℝ) :
    let u := uniformNode t n
    let h := t.val/n
    let V := fun ω => ∑ l ∈ Finset.range k,
      taylorMajorant D i ζ (u l).val.toNNReal (u (l+1)).val.toNNReal B h ω
    Integrable V P ∧ (∫ ω, V ω ∂P) =
      k*(8*(‖ζ‖*sqrt h)^3*(∫ z : ℝ, |z|^3 ∂gaussianReal 0 1) + (B*h)^3 +
        2*(‖ζ‖*sqrt h)*(∫ z : ℝ, |z| ∂gaussianReal 0 1)*(B*h) + (B*h)^2) := by
  let u := uniformNode t n
  let h := t.val/n
  let Y l := projectedIncrement D i ζ (u l).val.toNNReal (u (l+1)).val.toNNReal
  let F l := taylorMajorant D i ζ (u l).val.toNNReal (u (l+1)).val.toNNReal B h
  have hi (l : ℕ) (hl : l < k) := projected_uniform_abs_moment D i ζ t (hl.trans_le hk)
  have h₁ (l : ℕ) (hl : l < k) : Integrable (fun ω => |Y l ω|) P := by simpa using (hi l hl 1).1
  have h₃ (l : ℕ) (hl : l < k) : Integrable (fun ω => |Y l ω|^3) P := (hi l hl 3).1
  have hF (l : ℕ) (hl : l < k) : Integrable (F l) P :=
    ((((h₃ l hl).const_mul 8).add (integrable_const _)).add (((h₁ l hl).const_mul 2).mul_const _)).add
      (integrable_const _)
  refine ⟨integrable_finsetSum _ (fun l hl => hF l (Finset.mem_range.mp hl)), ?_⟩
  change (∫ ω, ∑ l ∈ Finset.range k,F l ω ∂P) = _
  rw [integral_finsetSum _ (fun l hl => hF l (Finset.mem_range.mp hl))]
  have he (l : ℕ) (hl : l ∈ Finset.range k) :
      (∫ ω, F l ω ∂P) = 8*(‖ζ‖*sqrt h)^3*(∫ z : ℝ, |z|^3 ∂gaussianReal 0 1)+(B*h)^3+
        2*(‖ζ‖*sqrt h)*(∫ z : ℝ, |z| ∂gaussianReal 0 1)*(B*h)+(B*h)^2 := by
    have hl' := Finset.mem_range.mp hl
    have h1 := (hi l hl' 1).2
    simp only [pow_one] at h1
    have h3 := (hi l hl' 3).2
    change (∫ ω, 8*|Y l ω|^3+(B*h)^3+2*|Y l ω| * (B*h)+(B*h)^2 ∂P) = _
    have hA : Integrable (fun ω => 8*|Y l ω|^3+(B*h)^3) P := ((h₃ l hl').const_mul 8).add (integrable_const _)
    have hC : Integrable (fun ω => 2*|Y l ω| * (B*h)) P := ((h₁ l hl').const_mul 2).mul_const _
    have hAC : Integrable (fun ω => 8*|Y l ω|^3+(B*h)^3+2*|Y l ω| * (B*h)) P := hA.add hC
    rw [integral_add hAC (integrable_const _),integral_add hA hC,
      integral_add ((h₃ l hl').const_mul 8) (integrable_const _),integral_mul_const,
      integral_const_mul,integral_const_mul,integral_const,integral_const]
    change (∫ ω, |Y l ω| ∂P) = _ at h1
    change (∫ ω, |Y l ω|^3 ∂P) = _ at h3
    rw [h1,h3]
    simp [h,mul_assoc]
  rw [Finset.sum_congr rfl he]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,h]

end ParabolicKS
