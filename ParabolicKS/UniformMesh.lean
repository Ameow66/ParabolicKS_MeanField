module

public import ParabolicKS.QuadraticMesh

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

namespace ParabolicKS

/-- Equispaced nodes, continued constantly once the right endpoint is reached. -/
def uniformNode {T : ℝ} (t : Time T) (n k : ℕ) : Time T :=
  ⟨min ((k:ℝ)*(t.val/n)) t.val,le_min (by positivity [t.prop.1]) t.prop.1,(min_le_right _ _).trans t.prop.2⟩

theorem uniformNode_monotone {T : ℝ} (t : Time T) (n : ℕ) : Monotone (uniformNode t n) := by
  intro i j hij
  change min _ _ ≤ min _ _
  exact min_le_min (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (div_nonneg t.prop.1 (Nat.cast_nonneg _))) le_rfl

@[simp] theorem uniformNode_zero {T : ℝ} (t : Time T) (n : ℕ) : (uniformNode t n 0).val = 0 := by
  simp [uniformNode,min_eq_left t.prop.1]

theorem uniformNode_val {T : ℝ} (t : Time T) {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    (uniformNode t n k).val = (k:ℝ)*(t.val/n) := by
  apply min_eq_left
  calc
    _ ≤ (n:ℝ)*(t.val/n) := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (div_nonneg t.prop.1 (Nat.cast_nonneg _))
    _ = _ := by field_simp

theorem uniformNode_last {T : ℝ} (t : Time T) {n : ℕ} (hn : 0 < n) :
    uniformNode t n n = t := by
  apply Subtype.ext
  rw [uniformNode_val t hn le_rfl]
  field_simp

theorem uniformNode_step {T : ℝ} (t : Time T) {n k : ℕ} (hk : k < n) :
    (uniformNode t n (k+1)).val - (uniformNode t n k).val = t.val/n := by
  rw [uniformNode_val t (by omega) hk,uniformNode_val t (by omega) hk.le,Nat.cast_add_one]
  ring

/-- On every prefix of a uniform mesh the mean square of the weighted quadratic
error is O(1/n), with the same bound as on the full mesh. -/
theorem uniform_quadratic_error {d N T χ R ε Ω} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : Continuum d T χ R} {mode} (sys : Coupling (N := N) P c mode ε)
    (hd : 2 ≤ d) (hN : 2 ≤ N) (hχ : 0 ≤ χ) (hε : 0 < ε) (i : Fin N) (ζ : Space d)
    (t : Time T) {f : Space d → ℝ} (hf : Measurable f) (hf1 : ∀ x, |f x| ≤ 1) {n k : ℕ}
    (hn : 0 < n) (hk : k ≤ n) :
    (∫ ω, (quadraticMeshSum sys i ζ (uniformNode t n) f k ω)^2 ∂P) ≤
      (2*(∫ z : ℝ, |z|^4 ∂gaussianReal 0 1)+2)*(‖ζ‖^2*t.val)^2/n := by
  have h := (quadraticMeshSum_L2 sys hd hN hχ hε i ζ _ (uniformNode_monotone t n) hf hf1 k).2
  have he : (∑ l ∈ Finset.range k, (‖ζ‖^2*((uniformNode t n (l+1)).val-(uniformNode t n l).val))^2) =
      (k:ℝ)*(‖ζ‖^2*(t.val/n))^2 := by
    rw [Finset.sum_congr rfl (fun l hl => congrArg (fun z : ℝ => (‖ζ‖^2*z)^2)
      (uniformNode_step t ((Finset.mem_range.mp hl).trans_le hk)))]
    simp
  rw [he] at h
  let C := 2*(∫ z : ℝ, |z|^4 ∂gaussianReal 0 1)+2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine h.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (show (k:ℝ) ≤ n by exact_mod_cast hk) (sq_nonneg _)) hC).trans_eq ?_)
  dsimp only [C]
  field_simp

end ParabolicKS
