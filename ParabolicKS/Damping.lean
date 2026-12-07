module

public import ParabolicKS.Model

@[expose] public section
noncomputable section

namespace ParabolicKS

/-- Discrete version of the exponentially damped Fourier integral below (3.9).
The increment from j to j+1 enters with unit weight; earlier increments are damped. -/
def dampedSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℕ → ℝ) (M : ℕ → E) : ℕ → E
  | 0 => 0
  | j+1 => q j • dampedSum q M j + (M (j+1) - M j)

/-- Exponential damping costs a factor of at most two on the full mesh.
On the right is a bound for the *undamped* partial sums, not the sum of absolute increments. -/
theorem dampedSum_max_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℕ → ℝ) (M : ℕ → E) (n : ℕ) {K : ℝ} (hM : ∀ j ≤ n, ‖M j‖ ≤ K)
    (hq : ∀ j < n, q j ∈ Set.Icc (0 : ℝ) 1) :
    ∀ j ≤ n, ‖dampedSum q M j‖ ≤ 2*K := by
  have hr : ∀ j ≤ n, ‖M j - dampedSum q M j‖ ≤ K := by
    intro j
    induction j with
    | zero => intro _; simpa [dampedSum] using hM 0 (Nat.zero_le _)
    | succ j ih =>
      intro hj
      have h := hq j hj
      have he : M (j+1) - dampedSum q M (j+1) =
          (1-q j) • M j + q j • (M j - dampedSum q M j) := by
        rw [dampedSum, sub_smul, one_smul, smul_sub]
        abel
      rw [he]
      calc
        _ ≤ ‖(1-q j) • M j‖ + ‖q j • (M j-dampedSum q M j)‖ := norm_add_le _ _
        _ ≤ (1-q j)*K + q j*K := by
          simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg h.1,
            abs_of_nonneg (sub_nonneg.mpr h.2)]
          exact add_le_add (mul_le_mul_of_nonneg_left (hM j (by omega)) (sub_nonneg.mpr h.2))
            (mul_le_mul_of_nonneg_left (ih (by omega)) h.1)
        _ = K := by ring
  intro j hj
  calc
    _ = ‖M j - (M j - dampedSum q M j)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖M j‖ + ‖M j - dampedSum q M j‖ := norm_sub_le _ _
    _ ≤ 2 * K := by linarith [hM j hj, hr j hj]

theorem heat_damping_mem_Icc {d : ℕ} (ζ : Space d) {s t : ℝ} (hst : s ≤ t) :
    Real.exp (-(t-s)*‖ζ‖^2) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hst)) (sq_nonneg _))⟩

end ParabolicKS
