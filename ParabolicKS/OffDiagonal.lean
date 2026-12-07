module

public import ParabolicKS.DiagonalKernel
public import ParabolicKS.FrequencyMeasurable
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology

namespace ParabolicKS

/-- At a positive time where two paths are separated the off-diagonal history
is absolutely integrable near zero lag, even without a cutoff. -/
theorem off_diagonal_integrable {d T t decay} (X Y : Path d T) (ht : t∈Ioc 0 T)
    (hdecay : 0≤decay) (hsep : atTime X t ≠ atTime Y t) :
    ∃ η ∈ Ioc 0 t, IntegrableOn (fun u => exp (-decay*u) • gradHeat d u
      (atTime X t-atTime Y (t-u))) (Ioc 0 η) := by
  have hT := ht.1.le.trans ht.2
  let q (u : ℝ) := atTime X t-Y (projIcc 0 T hT (t-u))
  have hq : Continuous q := continuous_const.sub (Y.continuous.comp
    (continuous_projIcc.comp (continuous_const.sub continuous_id)))
  have he {u : ℝ} (hu : t-u∈Icc 0 T) : q u=atTime X t-atTime Y (t-u) := by
    simp only [q,projIcc_of_mem hT hu,atTime,dite_eq_left hu]
  have h₀ : 0<‖q 0‖ := by
    rw [he (by simpa using (show t∈Icc 0 T from ⟨ht.1.le,ht.2⟩)),sub_zero]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hsep)
  let c := (‖q 0‖/2)^2/4
  have hc : 0<c := by dsimp [c]; positivity
  let a := (d:ℝ)/2+1
  let K := (4*π)^(-(d:ℝ)/2)*(‖q 0‖+1)/2
  have hK : 0≤K := by dsimp [K]; positivity
  have henv := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a c hc).comp tendsto_inv_nhdsGT_zero
  have hs : ∀ᶠ u in 𝓝[>] (0:ℝ), (u⁻¹)^a*exp (-c*u⁻¹)<1 :=
    henv.eventually_lt_const zero_lt_one
  have hl : ∀ᶠ u in 𝓝[>] (0:ℝ), ‖q 0‖/2 < ‖q u‖ :=
    (hq.norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt (half_lt_self h₀)
  have hh : ∀ᶠ u in 𝓝[>] (0:ℝ), ‖q u‖<‖q 0‖+1 :=
    (hq.norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const (by linarith)
  obtain ⟨b,hb,hbnd⟩ := (nhdsGT_basis (0:ℝ)).mem_iff.mp (hs.and (hl.and hh))
  let η := min t (b/2)
  have hη : η ∈ Ioc 0 t := ⟨lt_min ht.1 (half_pos hb),min_le_left _ _⟩
  refine ⟨η,hη,?_⟩
  have hm : Measurable (fun u : ℝ => exp (-decay*u) • gradHeat d u (atTime X t-atTime Y (t-u))) := by
    have hq' := (measurable_const.sub ((measurable_atTime Y).comp (measurable_const.sub measurable_id)) :
      Measurable (fun u : ℝ => atTime X t-atTime Y (t-u)))
    have hY := measurable_atTime Y
    unfold gradHeat heat
    fun_prop (disch := assumption)
  apply (integrableOn_const (μ := (volume : Measure ℝ)) (by simp : volume (Ioc 0 η)≠⊤) (C := K)).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with u hu
  have hu₀ := hu.1
  have hut := hu.2.trans hη.2
  obtain ⟨hen,hl',hh'⟩ := hbnd (show u∈Ioo 0 b from ⟨hu₀,(hu.2.trans (min_le_right _ _)).trans_lt (half_lt_self hb)⟩)
  rw [← he ⟨sub_nonneg.mpr hut,by linarith [ht.2]⟩,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  apply (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr (by nlinarith))).trans
  rw [gradHeat,norm_smul,Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos (heat_pos d hu₀ _),abs_of_pos (by positivity : 0<2*u),
    heat,Real.mul_rpow (by positivity) hu₀.le]
  have hp : u^(-(d:ℝ)/2)/u=(u⁻¹)^a := by
    rw [Real.inv_rpow hu₀.le,← Real.rpow_neg hu₀.le,div_eq_mul_inv,← Real.rpow_neg_one,← Real.rpow_add hu₀]
    congr 1; dsimp [a]; ring
  have hx : exp (-(‖q u‖^2)/(4*u)) ≤ exp (-c*u⁻¹) := by
    apply exp_le_exp.mpr
    dsimp only [c]
    field_simp
    nlinarith [sq_le_sq' (by linarith [norm_nonneg (q u)] : -‖q u‖≤‖q 0‖/2) hl'.le]
  calc
    _ = ((4*π)^(-(d:ℝ)/2)*‖q u‖/2)*((u⁻¹)^a*exp (-(‖q u‖^2)/(4*u))) := by rw [← hp]; ring
    _ ≤ K*((u⁻¹)^a*exp (-c*u⁻¹)) := by
      apply mul_le_mul _ (mul_le_mul_of_nonneg_left hx (by positivity)) (by positivity) hK
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh'.le (by positivity)) (by norm_num)
    _ ≤ K := mul_le_of_le_one_right hK hen.le

end ParabolicKS
