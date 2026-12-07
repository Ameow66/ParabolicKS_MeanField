module

public import ParabolicKS.FieldKernels

@[expose] public section
noncomputable section
open MeasureTheory Set Real

namespace ParabolicKS

def heatSpatialSlope (d : ℕ) (h : ℝ) := (4*π)^(-(d:ℝ)/2)*h^(-((d:ℝ)+1)/2)
def gradHeatSpatialSlope (d : ℕ) (h : ℝ) := 3/2*(4*π)^(-(d:ℝ)/2)*h^(-((d:ℝ)+2)/2)

theorem heatSpatialSlope_nonneg (d : ℕ) {h : ℝ} (hh : 0 < h) : 0 ≤ heatSpatialSlope d h := by unfold heatSpatialSlope; positivity
theorem gradHeatSpatialSlope_nonneg (d : ℕ) {h : ℝ} (hh : 0 < h) : 0 ≤ gradHeatSpatialSlope d h := by unfold gradHeatSpatialSlope; positivity

theorem heat_lipschitz_uniform {d} {h u : ℝ} (hh : 0 < h) (hu : h ≤ u) (x y : Space d) :
    |heat d u x-heat d u y| ≤ heatSpatialSlope d h*‖x-y‖ := by
  have hu₀ := hh.trans_le hu
  have hh' : heatSpatialSlope d u ≤ heatSpatialSlope d h :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hh hu
      (show -((d:ℝ)+1)/2 ≤ 0 by linarith [Nat.cast_nonneg (α := ℝ) d])) (by positivity)
  have hb (z : Space d) : ‖fderiv ℝ (heat d u) z‖ ≤ heatSpatialSlope d h := by
    rw [(hasFDerivAt_heat d u z).fderiv,norm_smul,innerSL_apply_norm]
    have h := gradHeat_size_power d hu₀ z
    rw [gradHeat,norm_smul] at h
    exact h.trans hh'
  exact (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hasFDerivAt_heat d u z).differentiableAt) (fun z _ => hb z)
    (mem_univ y) (mem_univ x)

theorem gradient_lipschitz_uniform {d} {h u : ℝ} (hh : 0 < h) (hu : h ≤ u) (x y : Space d) :
    ‖gradHeat d u x-gradHeat d u y‖ ≤ gradHeatSpatialSlope d h*‖x-y‖ := by
  apply (gradHeat_slope_power d (hh.trans_le hu) x y).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hh hu
    (show -((d:ℝ)+2)/2 ≤ 0 by linarith [Nat.cast_nonneg (α := ℝ) d])) (by positivity)

theorem gradient_size_uniform {d} {h u : ℝ} (hh : 0 < h) (hu : h ≤ u) (z : Space d) :
    ‖gradHeat d u z‖ ≤ heatSpatialSlope d h := (gradHeat_size_power d (hh.trans_le hu) z).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hh hu
        (show -((d:ℝ)+1)/2 ≤ 0 by linarith [Nat.cast_nonneg (α := ℝ) d])) (by positivity))

theorem heat_shift_lipschitz {d} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {v L : ℝ} (hv : 0 < v) (hL : 0 ≤ L) {f : Space d → E} (hf : Measurable f)
    (hLip : ∀ x y, ‖f x-f y‖ ≤ L*‖x-y‖) (x : Space d) :
    ‖(∫ z, heat d v z • f (x-z))-f x‖ ≤ L*commutatorConstant d*sqrt v := by
  let k := L*commutatorConstant d*sqrt v
  have hi := (integrable_heat d (show 0<2*v by positivity)).const_mul k
  have hh : Measurable (heat d v) := by unfold heat; fun_prop
  have hm : Measurable (fun z => heat d v z • (f (x-z)-f x)) :=
    hh.smul ((hf.comp (measurable_const.sub measurable_id)).sub_const _)
  have hpt (z : Space d) : ‖heat d v z • (f (x-z)-f x)‖ ≤ k*heat d (2*v) z := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (heat_pos d hv _)]
    have hx : (x-z)-x = -z := by abel
    calc
      _ ≤ heat d v z*(L*‖z‖) := mul_le_mul_of_nonneg_left (by simpa only [hx,norm_neg] using hLip (x-z) x) (heat_pos d hv _).le
      _ = L*(‖z‖*heat d v z) := by ring
      _ ≤ _ := by simpa [k,commutatorConstant,mul_assoc] using mul_le_mul_of_nonneg_left (radius_mul_heat_le d hv z) hL
  have hdiff := hi.mono' hm.aestronglyMeasurable (ae_of_all _ hpt)
  have hconst := (integrable_heat d hv).smul_const (f x)
  have he (z : Space d) : heat d v z • f (x-z) =
      heat d v z • (f (x-z)-f x)+heat d v z • f x := by rw [smul_sub,sub_add_cancel]
  simp_rw [he,integral_add hdiff hconst,integral_smul_const,integral_heat d hv,one_smul,add_sub_cancel_right]
  have H := norm_integral_le_of_norm_le hi (ae_of_all _ hpt)
  simpa only [integral_const_mul,integral_heat d (show 0<2*v by positivity),mul_one] using H

theorem heat_lag_increment {d} {h u v : ℝ} (hh : 0 < h) (hu : h ≤ u) (hv : 0 < v) (x : Space d) :
    |heat d (u+v) x-heat d u x| ≤ heatSpatialSlope d h*commutatorConstant d*sqrt v := by
  have he := heat_shift_lipschitz hv (heatSpatialSlope_nonneg d hh) (f := heat d u)
    (by unfold heat; fun_prop) (heat_lipschitz_uniform hh hu) x
  simpa only [smul_eq_mul, mul_comm (heat d v _),heat_semigroup (hh.trans_le hu) hv,Real.norm_eq_abs] using he

theorem gradHeat_lag_increment {d} {h u v : ℝ} (hh : 0 < h) (hu : h ≤ u) (hv : 0 < v) (x : Space d) :
    ‖gradHeat d (u+v) x-gradHeat d u x‖ ≤ gradHeatSpatialSlope d h*commutatorConstant d*sqrt v := by
  have he := heat_shift_lipschitz hv (gradHeatSpatialSlope_nonneg d hh) (f := gradHeat d u)
    (by unfold gradHeat heat; fun_prop) (gradient_lipschitz_uniform hh hu) x
  simpa only [gradHeat_semigroup (hh.trans_le hu) hv] using he

end ParabolicKS
