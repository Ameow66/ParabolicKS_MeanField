module

public import ParabolicKS.Fluctuations
public import ParabolicKS.HistoryFields
public import ParabolicKS.TrajectoryStability

@[expose] public section
noncomputable section
open Real

namespace ParabolicKS

def crudeExponent (d : ℕ) (β : ℝ) := β*((d:ℝ)-1)/2

theorem cutoff_rate_pos {d : ℕ} {β : ℝ} (hβ : 0 < β) (hcut : β < 1/((d:ℝ)+1)) :
    0 < rate d β := by
  have h := (lt_div_iff₀ (by positivity : 0 < (d:ℝ)+1)).mp hcut
  unfold rate; apply lt_min <;> nlinarith

theorem cutoff_scale_bounds {d N : ℕ} {χ β : ℝ} (hd : 2 ≤ d) (hN : 2 ≤ N) (hχ : 0 ≤ χ)
    (hβ : 0 < β) (hcut : β < 1/((d:ℝ)+1)) :
    let ε := cutoff N β
    let n : ℝ := N
    0 < ε ∧ ε ≤ 1 ∧
      fluctuationScale d N (ε/2) ≤ 2^(((d:ℝ)+1)/2)*n^(-rate d β) ∧
      sqrt ε+diagonalBound d N χ ε ≤ (1+4*sourceCoefficient d χ)*n^(-rate d β) ∧
      ε^(-((d:ℝ)-1)/2) = n^(crudeExponent d β) := by
  let n : ℝ := N
  let q := ((d:ℝ)+1)/2
  let u := crudeExponent d β
  let ε := cutoff N β
  let r := rate d β
  have hn₂ : 2 ≤ n := by dsimp [n]; exact_mod_cast hN
  have hn : 0 < n := by linarith
  have hn₁ : 1 ≤ n := by linarith
  have hε : 0<ε := rpow_pos_of_pos hn _
  have hε₁ : ε≤1 := rpow_le_one_of_one_le_of_nonpos hn₁ (by linarith)
  have hu : ε^(-((d:ℝ)-1)/2)=n^u := by
    change (n^(-β))^(-((d:ℝ)-1)/2)=n^(β*((d:ℝ)-1)/2)
    rw [← rpow_mul hn.le]; congr 1; ring
  refine ⟨hε,hε₁,?_,?_,hu⟩
  · have hs : (sqrt n)⁻¹ = n^(-(1/2:ℝ)) := by rw [Real.sqrt_eq_rpow,Real.rpow_neg hn.le]
    have he : (ε/2)^(-q) = 2^q*n^(β*q) := by
      rw [div_rpow hε.le (by norm_num),rpow_neg (by norm_num : (0:ℝ)≤2),div_inv_eq_mul]
      change (n^(-β))^(-q)*2^q=_
      rw [← rpow_mul hn.le,neg_mul_neg,mul_comm]
    change (sqrt n)⁻¹*(ε/2)^(-((d:ℝ)+1)/2) ≤ 2^q*n^(-r)
    rw [show -((d:ℝ)+1)/2 = -q by dsimp [q]; ring,he,hs,mul_left_comm,← rpow_add hn]
    apply mul_le_mul_of_nonneg_left _ (rpow_nonneg (by norm_num) _)
    apply rpow_le_rpow_of_exponent_le hn₁
    have h := min_le_right (β/2) ((1-((d:ℝ)+1)*β)/2)
    change r ≤ _ at h
    dsimp only [q]; linarith
  · have hs : sqrt ε ≤ n^(-r) := by
      rw [sqrt_eq_rpow]; change (n^(-β))^(1/2:ℝ)≤_
      rw [← rpow_mul hn.le]
      apply rpow_le_rpow_of_exponent_le hn₁
      have h : r ≤ β/2 := min_le_left _ _
      linarith
    have hδ : diagonalBound d N χ ε ≤ 4*sourceCoefficient d χ*n^(-r) := by
      have hM := sourceCoefficient_nonneg hd hχ
      have hinv : (n-1)⁻¹ ≤ 2*n⁻¹ := by
        rw [← div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ (by linarith) hn]
        linarith
      have hδeq : diagonalBound d N χ ε = (n-1)⁻¹*(2*sourceCoefficient d χ*n^u) := by
        unfold diagonalBound sourceCoefficient; rw [← hu]; dsimp only [n]; ring
      rw [hδeq]
      calc
        _ ≤ (2*n⁻¹)*(2*sourceCoefficient d χ*n^u) := mul_le_mul_of_nonneg_right hinv (by positivity)
        _ = 4*sourceCoefficient d χ*n^(u-1) := by rw [rpow_sub hn,Real.rpow_one]; ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply rpow_le_rpow_of_exponent_le hn₁
          have h := (lt_div_iff₀ (by positivity : 0 < (d:ℝ)+1)).mp hcut
          have hr : r ≤ β/2 := min_le_left _ _
          dsimp only [u,crudeExponent]; nlinarith
    exact (add_le_add hs hδ).trans_eq (by ring)

end ParabolicKS
