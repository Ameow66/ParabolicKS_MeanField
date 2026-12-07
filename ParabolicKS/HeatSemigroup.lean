module

public import ParabolicKS.HeatBounds
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section
noncomputable section
open MeasureTheory Real Set

namespace ParabolicKS

theorem heat_complete_square {d : ℕ} {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (w z : Space d) :
    heat d u (w-z)*heat d v z = heat d (u+v) w*
      heat d (u*v/(u+v)) (z-(v/(u+v)) • w) := by
  have huv : 0 < u+v := by positivity
  have hscale : 0 < u*v/(u+v) := by positivity
  unfold heat
  rw [mul_mul_mul_comm,mul_mul_mul_comm ((4*π*(u+v))^(-(d:ℝ)/2)),
    ← Real.mul_rpow (by positivity) (by positivity),← Real.mul_rpow (by positivity) (by positivity),
    ← exp_add,← exp_add]
  congr 1
  · congr 1; field_simp
  · congr 1
    simp only [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hv huv),real_inner_smul_right,
      real_inner_comm z w]
    field_simp; ring

theorem heat_semigroup {d : ℕ} {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (w : Space d) :
    (∫ z, heat d u (w-z)*heat d v z) = heat d (u+v) w := by
  simp_rw [heat_complete_square hu hv w]
  rw [integral_const_mul,integral_sub_right_eq_self, integral_heat d (by positivity),mul_one]

theorem heat_first_vector_moment {d : ℕ} {v : ℝ} (hv : 0 < v) :
    Integrable (fun z : Space d => heat d v z • z) ∧ (∫ z : Space d, heat d v z • z) = 0 := by
  have hi := (integrable_heat d (show 0 < 2*v by positivity)).const_mul
    ((sqrt 8/(2:ℝ)^(-(d:ℝ)/2))*sqrt v)
  constructor
  · apply hi.mono' (by unfold heat; fun_prop)
    apply ae_of_all
    intro z
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (heat_pos d hv z),mul_comm]
    exact radius_mul_heat_le d hv z
  · have he (z : Space d) : heat d v (-z) • (-z) = -(heat d v z • z) := by simp [heat]
    have h := integral_neg_eq_self (μ := (volume : Measure (Space d))) (fun z => heat d v z • z)
    simp_rw [he,integral_neg] at h
    have htwo : (2:ℝ) • (∫ z : Space d, heat d v z • z) = 0 := by
      rw [two_smul, ← neg_add_cancel (∫ z : Space d, heat d v z • z)]
      exact congrArg (fun y => y+(∫ z : Space d, heat d v z • z)) h.symm
    exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)

theorem gradHeat_semigroup {d : ℕ} {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (w : Space d) :
    (∫ z, heat d v z • gradHeat d u (w-z)) = gradHeat d (u+v) w := by
  let m := u*v/(u+v)
  let c := (v/(u+v)) • w
  have hm : 0 < m := div_pos (mul_pos hu hv) (add_pos hu hv)
  let k := -(heat d (u+v) w)/(2*u)
  have hprod (z : Space d) : heat d v z • gradHeat d u (w-z) =
      k • (heat d m (z-c) • ((w-c)-(z-c))) := by
    unfold gradHeat
    rw [smul_smul,smul_smul,show (w-c)-(z-c)=w-z by abel]
    congr 1
    have h := heat_complete_square hu hv w z
    dsimp [k,m,c]
    linear_combination -(1/(2*u))*h
  simp_rw [hprod, integral_smul]
  rw [show (∫ z, heat d m (z-c) • ((w-c)-(z-c))) =
    ∫ z, heat d m z • ((w-c)-z) from integral_sub_right_eq_self (fun z => heat d m z • ((w-c)-z)) c]
  simp_rw [show ∀ z : Space d, heat d m z • ((w-c)-z) = heat d m z • (w-c)-heat d m z • z
    from fun z => smul_sub (heat d m z) (w-c) z]
  rw [integral_sub ((integrable_heat d hm).smul_const _) (heat_first_vector_moment hm).1,
    integral_smul_const,integral_heat d hm,one_smul,(heat_first_vector_moment hm).2,sub_zero]
  change k • (w-(v/(u+v)) • w) = _
  have he : w-(v/(u+v)) • w = (1-v/(u+v)) • w := by rw [sub_smul,one_smul]
  rw [he,smul_smul,gradHeat]
  congr 1
  dsimp [k]
  field_simp [(add_pos hu hv).ne']; ring

end ParabolicKS
