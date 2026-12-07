module

public import ParabolicKS.Model

@[expose] public section
noncomputable section
open MeasureTheory

namespace ParabolicKS

theorem source_eq_zero_of_le {d T} {χ decay ε t : ℝ} (ht : t ≤ ε)
    (z : Path d T) (x : Space d) : source χ decay ε z t x = 0 := by
  simp [source, max_eq_right (sub_nonpos.mpr ht)]

/-- (2.8) on a fixed configuration. Both the omitted term and the denominator change. -/
theorem diagonal_identity {d N : ℕ} (hN : 2 ≤ N) (i : Fin N) (F : Fin N → Space d) :
    average .exclusive i F - average .inclusive i F =
      ((N : ℝ) - 1)⁻¹ • (average .inclusive i F - F i) := by
  have hn : (N : ℝ) ≠ 0 := by positivity
  have hn1 : (N : ℝ) - 1 ≠ 0 := by
    have h : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hs := Finset.sum_erase_add (s := Finset.univ) F (Finset.mem_univ i)
  rw [← eq_sub_iff_add_eq] at hs
  simp only [average, hs, smul_sub, smul_smul]
  have coeff : ((N : ℝ)-1)⁻¹ - (N : ℝ)⁻¹ = ((N : ℝ)-1)⁻¹ * (N : ℝ)⁻¹ := by
    field_simp
    ring
  rw [← coeff, sub_smul]
  abel

/-- The two Brownian terms cancel pathwise on one event for all labels and times. -/
theorem synchronous_difference {d N T χ R ε} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {c : Continuum d T χ R} {mode} (s : Coupling (N := N) P c mode ε) :
    ∀ᵐ ω ∂P, ∀ i (t : Time T), s.particle i ω t - s.reference i ω t =
      (∫ u in (0 : ℝ)..t.1, particleDrift c mode ε (fun j => s.particle j ω) i u
        (atTime (s.particle i ω) u)) -
      ∫ u in (0 : ℝ)..t.1, c.drift u (atTime (s.reference i ω) u) := by
  filter_upwards [s.particle_eq, s.reference_eq] with ω hX hY i t
  rw [hX i t, hY i t]
  abel

end ParabolicKS
