module

public import ParabolicKS.Statement

@[expose] public section
noncomputable section
open MeasureTheory

namespace ParabolicKS

private theorem tail_of_moment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : ℕ} (hN : 2 ≤ N) {E : Ω → ℝ} (hE : ∀ ω, 0 ≤ E ω)
    {p α γ r C : ℝ} (hp : 0 < p) (hC : 0 < C) (hgap : γ ≤ p * (r-α))
    (h : MomentBound p r C P N E) : TailBound α γ (C ^ p) P N E := by
  let n : ℝ := N
  have hn : 1 ≤ n := by dsimp [n]; exact_mod_cast (show 1 ≤ N by omega)
  have hn' : 0 < n := by linarith
  have hpos : 0 < n ^ (-α) := Real.rpow_pos_of_pos hn' _
  have hraw := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all P (fun ω => Real.rpow_nonneg (hE ω) p)) h.1 ((n^(-α))^p)
  have hset : {ω | (n^(-α))^p ≤ (E ω)^p} = {ω | n^(-α) ≤ E ω} := by
    ext ω
    exact Real.rpow_le_rpow_iff hpos.le (hE ω) hp
  rw [hset] at hraw
  have hI : 0 ≤ ∫ ω, (E ω)^p ∂P := integral_nonneg (fun ω => Real.rpow_nonneg (hE ω) p)
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hI (1/p)) h.2 hp.le
  rw [← Real.rpow_mul hI, one_div_mul_cancel hp.ne', Real.rpow_one] at hpow
  change P.real {ω | n^(-α) ≤ E ω} ≤ C ^ p * n ^ (-γ)
  calc
    _ ≤ (C * n ^ (-r)) ^ p / (n ^ (-α)) ^ p := by
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hpos _)).2
      simpa only [mul_comm] using hraw.trans hpow
    _ = C ^ p * n ^ ((-r)*p - (-α)*p) := by
      rw [Real.mul_rpow hC.le (Real.rpow_nonneg hn'.le _),
        ← Real.rpow_mul hn'.le, ← Real.rpow_mul hn'.le, Real.rpow_sub hn']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn (by linarith)) (Real.rpow_nonneg hC.le _)

universe u
/-- Equation (1.10) at all real orders implies (1.11), with the same uniformity over systems. -/
theorem tailClaim_of_momentClaim {d : ℕ} {T χ R β : ℝ}
    (h : MomentClaim.{u} d T χ R β) : TailClaim.{u} d T χ R β := by
  intro α _ hα γ hγ
  let p := max 1 (γ / (rate d β - α))
  have hp : 1 ≤ p := le_max_left _ _
  have hgap : γ ≤ p * (rate d β - α) :=
    (div_le_iff₀ (sub_pos.mpr hα)).1 (le_max_right _ _)
  obtain ⟨C, hC, hbound⟩ := h p hp
  refine ⟨C^p, Real.rpow_pos_of_pos hC _, ?_⟩
  intro N hN mode c Ω _ P _ s
  exact tail_of_moment P hN (fun _ => trajectoryError_nonneg _ _) (by linarith : 0 < p)
    hC hgap (hbound N hN mode c Ω P s)

/-- Closes the tail part of the target; the remaining premise is exactly (1.10). -/
theorem theorem11Target_iff_uniform_moments : Theorem11Target.{u} ↔
    ∀ (d : ℕ), 2 ≤ d → ∀ T χ R β : ℝ, 0 < T → 0 < χ → 0 < β →
      β < 1 / ((d : ℝ)+1) → MomentClaim.{u} d T χ R β := by
  constructor
  · intro h d hd T χ R β hT hχ hβ hcut
    exact (h d hd T χ R β hT hχ hβ hcut).1
  · intro h d hd T χ R β hT hχ hβ hcut
    have hm := h d hd T χ R β hT hχ hβ hcut
    exact ⟨hm, tailClaim_of_momentClaim hm⟩

end ParabolicKS
