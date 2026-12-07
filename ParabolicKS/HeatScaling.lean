module

public import ParabolicKS.HeatBounds

@[expose] public section
noncomputable section
open Real MeasureTheory Set

namespace ParabolicKS

theorem heat_scaling {d : ℕ} {u : ℝ} (hu : 0<u) (x : Space d) :
    heat d u (sqrt u • x) = u^(-(d:ℝ)/2)*heat d 1 x := by
  have hnorm : ‖sqrt u • x‖=sqrt u*‖x‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
  simp only [heat,hnorm,mul_pow,sq_sqrt hu.le,mul_one,Real.mul_rpow (by positivity : 0≤4*π) hu.le]
  rw [show -(u*‖x‖^2)/(4*u)=-(‖x‖^2)/4 by field_simp]
  ring

/-- Exact gradient mass in Lemma 2.1, with the normalization of (1.1). -/
theorem gradHeat_mass_scaling (d : ℕ) {u : ℝ} (hu : 0<u) :
    (∫ x, ‖gradHeat d u x‖) = (∫ x, ‖gradHeat d 1 x‖)/sqrt u := by
  have hnorm (x : Space d) : ‖gradHeat d u (sqrt u • x)‖ =
      (u^(-(d:ℝ)/2)/sqrt u)*‖gradHeat d 1 x‖ := by
    simp only [gradHeat,norm_smul,Real.norm_eq_abs,abs_div,abs_neg,abs_mul,abs_of_nonneg (Real.rpow_nonneg hu.le _),
      abs_of_pos (heat_pos d one_pos _),heat_scaling hu,abs_of_nonneg (sqrt_nonneg u),
      abs_of_pos (show 0<2*u by positivity),mul_one,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    field_simp
    ring_nf
    rw [sq_sqrt hu.le]; ring
  have H := Measure.integral_comp_smul_of_nonneg (volume : Measure (Space d)) (fun x => ‖gradHeat d u x‖)
    (sqrt u) (hR := sqrt_nonneg _)
  have hp : (sqrt u)^d=u^((d:ℝ)/2) := by
    rw [sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul hu.le]
    congr 1; ring
  simp only [hnorm,integral_const_mul,finrank_euclideanSpace_fin,hp,smul_eq_mul] at H
  rw [show -(d:ℝ)/2=-((d:ℝ)/2) by ring,Real.rpow_neg hu.le] at H
  have hpos : 0<u^((d:ℝ)/2) := Real.rpow_pos_of_pos hu _
  field_simp at H ⊢
  linarith

end ParabolicKS
