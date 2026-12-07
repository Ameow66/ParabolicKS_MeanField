module

public import ParabolicKS.ContinuousPhase

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology ENNReal NNReal

namespace ParabolicKS

def meanCosineResidual {d N T χ R} (c : Continuum d T χ R) (mode : Convention) (ε : ℝ)
    (X : Fin N → Path d T) (ζ : Space d) (a : ℝ) (t : Time T) :=
  (N:ℝ)⁻¹*∑ i, cosineResidual c mode ε X i ζ a t

theorem continuous_cosineResidual {d N T χ R ε} (hd : 2 ≤ d) (hN : 2 ≤ N) (hT : 0 ≤ T)
    (hχ : 0 ≤ χ) (hε : 0 < ε) (c : Continuum d T χ R) (mode : Convention)
    (X : Fin N → Path d T) (i : Fin N) (ζ : Space d) (a : ℝ) :
    Continuous (cosineResidual c mode ε X i ζ a) := by
  let x := phaseAt a ζ (X i)
  let b := fun r => inner ℝ ζ (driftAlong c mode ε X i r)
  have hxm : Measurable x := measurable_const.add
    ((innerSL ℝ ζ).continuous.measurable.comp (measurable_atTime (X i)))
  have hxb := (continuousOn_iff_continuous_domRestrict.mp (continuousOn_phaseAt a ζ (X i)))
  have hI : IntegrableOn b (Icc 0 T) :=
    (innerSL ℝ ζ).integrable_comp (integrableOn_driftAlong hd hN hT hχ hε c mode X i)
  have hI₁ : IntegrableOn (fun r => sin (x r)*b r) (Icc 0 T) :=
    hI.norm.mono' (hxm.sin.aemeasurable.mul hI.aemeasurable).aestronglyMeasurable
      (ae_of_all _ fun r => by
        rw [Real.norm_eq_abs,abs_mul,Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _))
  have hI₂ : IntegrableOn (fun r => cos (x r)) (Icc 0 T) :=
    (integrableOn_const measure_Icc_lt_top.ne (C := (1:ℝ))).mono'
      hxm.cos.aestronglyMeasurable (ae_of_all _ fun r => abs_cos_le_one _)
  have hc {F : ℝ → ℝ} (h : IntegrableOn F (Icc 0 T)) :
      Continuous (fun t : Time T => ∫ r in (0:ℝ)..t.val,F r) := by
    rw [← uIcc_of_le hT] at h
    have hc' := intervalIntegral.continuousOn_primitive_interval h
    rw [uIcc_of_le hT] at hc'
    exact continuousOn_iff_continuous_domRestrict.mp hc'
  exact (((continuous_cos.comp hxb).sub continuous_const).add (hc hI₁)).add (continuous_const.mul (hc hI₂))

private theorem mean_sineNoiseSum {d N T χ R ε Ω} [MeasurableSpace Ω] {P : Measure Ω}
    {c : Continuum d T χ R} {mode} (sys : Coupling (N := N) P c mode ε)
    (ζ : Space d) (a : ℝ) (u : ℕ → Time T) (k : ℕ) (ω : Ω) :
    (N:ℝ)⁻¹*(∑ i, sineNoiseSum sys i ζ a u k ω) =
      phaseSum sys u ζ (fun z => sin (a+inner ℝ ζ z)) k ω := by
  simp only [sineNoiseSum,phaseSum,projectedIncrement,Fintype.sum_prod_type,phaseAt,atTime,dite_eq_left (u _).prop]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def nodeBelow {T : ℝ} (t : Time T) (n : ℕ) := ⌊(n:ℝ)*(t.val/T)⌋₊

theorem nodeBelow_le {T : ℝ} (hT : 0 < T) (t : Time T) (n : ℕ) : nodeBelow t n ≤ n := by
  apply Nat.floor_le_of_le
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) ((div_le_one hT).2 t.prop.2)

theorem uniformNode_nodeBelow_tendsto {T : ℝ} (hT : 0 < T) (t : Time T) :
    let endT : Time T := ⟨T,hT.le,le_rfl⟩
    Tendsto (fun m => uniformNode endT (meshCells m) (nodeBelow t (meshCells m))) atTop (𝓝 t) := by
  let endT : Time T := ⟨T,hT.le,le_rfl⟩
  let u m := uniformNode endT (meshCells m) (nodeBelow t (meshCells m))
  change Tendsto u atTop (𝓝 t)
  apply Metric.tendsto_nhds.mpr
  intro e he
  have hh := (tendsto_const_div_atTop_nhds_zero_nat T).comp meshCells_tendsto
  filter_upwards [hh.eventually_lt_const he] with m hm
  have hn : (0:ℝ) < meshCells m := by exact_mod_cast meshCells_pos m
  have hpos : 0 < T/(meshCells m:ℝ) := div_pos hT hn
  have heq : ((meshCells m:ℝ)*(t.val/T))*(T/meshCells m) = t.val := by field_simp
  have hl := mul_le_mul_of_nonneg_right (Nat.floor_le (show 0 ≤ (meshCells m:ℝ)*(t.val/T) by positivity [t.prop.1])) hpos.le
  have hr := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((meshCells m:ℝ)*(t.val/T))) hpos
  rw [heq] at hl hr
  change |(u m).val-t.val| < e
  rw [show (u m).val = (nodeBelow t (meshCells m):ℝ)*(T/meshCells m) from
    uniformNode_val endT (meshCells_pos m) (nodeBelow_le hT t _)]
  change |(⌊(meshCells m:ℝ)*(t.val/T)⌋₊:ℝ)*(T/meshCells m)-t.val| < e
  rw [abs_of_nonpos (sub_nonpos.mpr hl)]
  change T/(meshCells m:ℝ) < e at hm
  linarith

/-- Every fixed observation time admits the same left-endpoint approximation on the common
mesh. The time can subsequently range over a countable dense subset. -/
theorem mean_noise_at_time {d N T χ R ε Ω} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : Continuum d T χ R} {mode} (sys : Coupling (N := N) P c mode ε)
    (hd : 2 ≤ d) (hN : 2 ≤ N) (hT : 0 < T) (hχ : 0 ≤ χ) (hε : 0 < ε) (ζ : Space d) (a : ℝ)
    (t : Time T) :
    let endT : Time T := ⟨T,hT.le,le_rfl⟩
    ∀ᵐ ω ∂P, Tendsto (fun m => -(sqrt 2)*phaseSum sys (uniformNode endT (meshCells m)) ζ
      (fun z => sin (a+inner ℝ ζ z)) (nodeBelow t (meshCells m)) ω) atTop
      (𝓝 (meanCosineResidual c mode ε (fun j => sys.particle j ω) ζ a t)) := by
  let endT : Time T := ⟨T,hT.le,le_rfl⟩
  let u m := uniformNode endT (meshCells m)
  let k m := nodeBelow t (meshCells m)
  have hall := ae_all_iff.2 (fun i : Fin N => cosineResidual_mesh_limit sys hd hN hχ hε i ζ a endT k
    (fun m => nodeBelow_le hT t (meshCells m)))
  filter_upwards [hall] with ω hω
  let X := fun j => sys.particle j ω
  have hi (i : Fin N) : Tendsto (fun m => -(sqrt 2)*sineNoiseSum sys i ζ a (u m) (k m) ω) atTop
      (𝓝 (cosineResidual c mode ε X i ζ a t)) := by
    have hcont := (continuous_cosineResidual hd hN hT.le hχ hε c mode X i ζ a).continuousAt.tendsto.comp
      (uniformNode_nodeBelow_tendsto hT t)
    have h := hcont.sub (hω i)
    have h' : Tendsto (fun m => cosineResidual c mode ε X i ζ a (u m (k m)) -
        (cosineResidual c mode ε X i ζ a (u m (k m)) + sqrt 2*sineNoiseSum sys i ζ a (u m) (k m) ω))
        atTop (𝓝 (cosineResidual c mode ε X i ζ a t)) := by
      simpa only [Function.comp_def, sub_zero, X, u, k, endT] using h
    exact h'.congr' (Eventually.of_forall (fun m => by ring))
  have h := (tendsto_finsetSum Finset.univ (fun i _ => hi i)).const_mul (N:ℝ)⁻¹
  refine h.congr' (Eventually.of_forall (fun m => ?_))
  change (N:ℝ)⁻¹*(∑ i, -(sqrt 2)*sineNoiseSum sys i ζ a (u m) (k m) ω) =
    -(sqrt 2)*phaseSum sys (u m) ζ (fun z => sin (a+inner ℝ ζ z)) (k m) ω
  rw [← Finset.mul_sum,← mean_sineNoiseSum sys ζ a (u m) (k m) ω]
  ring

/-- Continuous-time form of the fixed-frequency maximal moment bound.
The supremum covers [0,T] and the estimate is uniform over all frequency offsets.
The factor √2 comes from the physical diffusion in the particle equation. -/
theorem continuous_frequency_max_moment {d N T χ R ε Ω} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : Continuum d T χ R} {mode} (sys : Coupling (N := N) P c mode ε)
    (hd : 2 ≤ d) (hN : 2 ≤ N) (hT : 0 < T) (hχ : 0 ≤ χ) (hε : 0 < ε) (ζ : Space d) (a : ℝ)
    {σ : ℝ} (hσ : 0 < σ) (hvar : (‖ζ‖^2/N)*T ≤ σ^2) {p : ℝ} (hp : 0 < p) :
    (∫⁻ ω, ⨆ t : Time T, ENNReal.ofReal
      ((|meanCosineResidual c mode ε (fun j => sys.particle j ω) ζ a t|/(sqrt 2*σ))^p) ∂P) ≤
      ENNReal.ofReal ((2*exp (1/2))*p*Gamma p) := by
  let endT : Time T := ⟨T,hT.le,le_rfl⟩
  let u m := uniformNode endT (meshCells m)
  let f (z : Space d) := sin (a+inner ℝ ζ z)
  have hf : Measurable f := by dsimp [f]; fun_prop
  let M m := phaseSum sys (u m) ζ f
  let H m ω := (meshAbsMax (M m) (meshCells m) ω/σ)^p
  let F (ω : Ω) (t : Time T) := meanCosineResidual c mode ε (fun j => sys.particle j ω) ζ a t
  let V (y : ℝ) := ENNReal.ofReal ((|y|/(sqrt 2*σ))^p)
  have hV : Continuous V := by
    dsimp [V]
    exact ENNReal.continuous_ofReal.comp ((continuous_abs.div_const _).rpow_const
      (fun _ => Or.inr hp.le))
  have hH (m : ℕ) := physical_mesh_moment hd hN hχ hε sys (u m) (uniformNode_monotone endT _)
    (uniformNode_zero _ _) ζ hf (fun _ => abs_sin_le_one _) (meshCells m) hσ hvar hp
  let : Nonempty (Time T) := ⟨endT⟩
  let r := TopologicalSpace.denseSeq (Time T)
  have hpoint := ae_all_iff.2 (fun j : ℕ => mean_noise_at_time sys hd hN hT hχ hε ζ a (r j))
  have hbound : ∀ᵐ ω ∂P, (⨆ t, V (F ω t)) ≤ liminf (fun m => ENNReal.ofReal (H m ω)) atTop := by
    filter_upwards [hpoint] with ω hω
    apply iSup_le
    have hc : Continuous (F ω) := continuous_const.mul (continuous_finsetSum _
      (fun i _ => continuous_cosineResidual hd hN hT.le hχ hε c mode _ i ζ a))
    have hclosed := isClosed_le (hV.comp hc) (continuous_const
      (y := liminf (fun m => ENNReal.ofReal (H m ω)) atTop))
    intro t
    refine (TopologicalSpace.denseRange_denseSeq (Time T)).induction_on
      (p := fun s => V (F ω s) ≤ liminf (fun m => ENNReal.ofReal (H m ω)) atTop) t hclosed ?_
    intro j
    let ix m := nodeBelow (r j) (meshCells m)
    have hm : Tendsto (fun m => V (-(sqrt 2)*M m (ix m) ω)) atTop (𝓝 (V (F ω (r j)))) :=
      hV.continuousAt.tendsto.comp (hω j)
    rw [← hm.liminf_eq]
    apply Filter.liminf_le_liminf (Eventually.of_forall (fun m => ?_))
    have hmax : |M m (ix m) ω| ≤ meshAbsMax (M m) (meshCells m) ω := by
      change ‖M m (ix m) ω‖₊ ≤ (Finset.range (meshCells m+1)).sup (fun l => ‖M m l ω‖₊)
      exact Finset.le_sup (f := fun l => ‖M m l ω‖₊) (Finset.mem_range.mpr
        (Nat.lt_succ_of_le (nodeBelow_le hT (r j) _)))
    apply ENNReal.ofReal_le_ofReal
    have hs : 0 < sqrt (2:ℝ) := sqrt_pos.2 (by norm_num)
    change (|-(sqrt 2)*M m (ix m) ω|/(sqrt 2*σ))^p ≤ _
    rw [abs_mul,abs_neg,abs_of_pos hs,mul_div_mul_left _ _ hs.ne']
    exact rpow_le_rpow (div_nonneg (abs_nonneg _) hσ.le)
      (div_le_div_of_nonneg_right hmax hσ.le) hp.le
  refine (lintegral_mono_ae hbound).trans ((lintegral_liminf_le' (fun m => (hH m).1.aemeasurable.ennreal_ofReal)).trans ?_)
  apply liminf_le_of_frequently_le (hu_le := isBoundedUnder_of ⟨⊥, fun _ => bot_le⟩)
  apply Eventually.frequently
  refine Eventually.of_forall (fun m => ?_)
  have hpos (ω : Ω) : 0 ≤ H m ω := rpow_nonneg (div_nonneg (NNReal.coe_nonneg _) hσ.le) _
  rw [← ofReal_integral_eq_lintegral_ofReal (hH m).1 (ae_of_all _ hpos)]
  exact ENNReal.ofReal_le_ofReal (hH m).2

end ParabolicKS
