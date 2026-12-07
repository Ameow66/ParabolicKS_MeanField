module

public import ParabolicKS.CutoffScales

@[expose] public section
noncomputable section

namespace ParabolicKS

/-- The best exponent supplied by (1.10), including the optimizing time cutoff. -/
theorem balanced_cutoff (d : ℕ) :
    (0:ℝ)<1/((d:ℝ)+2) ∧ 1/((d:ℝ)+2)<1/((d:ℝ)+1) ∧
    rate d (1/((d:ℝ)+2))=1/(2*((d:ℝ)+2)) ∧ ∀ β,rate d β ≤ 1/(2*((d:ℝ)+2)) := by
  have he : (1-((d:ℝ)+1)*(1/((d:ℝ)+2)))/2 = (1/((d:ℝ)+2))/2 := by field_simp; ring
  refine ⟨by positivity,one_div_lt_one_div_of_lt (by positivity) (by linarith),
    by rw [rate,he,min_self]; field_simp,?_⟩
  intro β
  have h : (1/((d:ℝ)+2))/2=1/(2*((d:ℝ)+2)) := by field_simp
  rw [← h]
  by_cases hb : β≤1/((d:ℝ)+2)
  · exact (min_le_left _ _).trans (by linarith)
  · apply (min_le_right _ _).trans
    rw [← he]
    have H := mul_le_mul_of_nonneg_left (le_of_not_ge hb) (show (0:ℝ)≤d+1 by positivity)
    linarith

end ParabolicKS
