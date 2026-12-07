module

public import ParabolicKS.MeshLimits
public import ParabolicKS.MeshMoment

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology ENNReal NNReal

namespace ParabolicKS

def phaseAt {d T} (a : ℝ) (ζ : Space d) (X : Path d T) (r : ℝ) :=
  a + inner ℝ ζ (atTime X r)

theorem continuousOn_phaseAt {d T} (a : ℝ) (ζ : Space d) (X : Path d T) :
    ContinuousOn (phaseAt a ζ X) (Icc 0 T) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have he : (Icc 0 T).domRestrict (phaseAt a ζ X) = fun t => a+inner ℝ ζ (X t) :=
    funext (fun t => by simp [Set.domRestrict,phaseAt,atTime,t.prop])
  rw [he]
  fun_prop

/-- Fourier residual read directly from the continuous particle path and its physical drift.
For a cosine test, this is minus √2 times the stochastic sine-phase integral. -/
def cosineResidual {d N T χ R} (c : Continuum d T χ R) (mode : Convention) (ε : ℝ)
    (X : Fin N → Path d T) (i : Fin N) (ζ : Space d) (a : ℝ) (t : Time T) :=
  let x := phaseAt a ζ (X i)
  let b := fun r => inner ℝ ζ (driftAlong c mode ε X i r)
  cos (x t.val)-cos (x 0)+(∫ r in (0:ℝ)..t.val, sin (x r)*b r) +
    ‖ζ‖^2*(∫ r in (0:ℝ)..t.val, cos (x r))

def sineNoiseSum {d N T χ R ε Ω} [MeasurableSpace Ω] {P : Measure Ω}
    {c : Continuum d T χ R} {mode} (sys : Coupling (N := N) P c mode ε)
    (i : Fin N) (ζ : Space d) (a : ℝ) (u : ℕ → Time T) (k : ℕ) (ω : Ω) :=
  ∑ l ∈ Finset.range k, sin (phaseAt a ζ (sys.particle i ω) (u l).val)*
    projectedIncrement sys.drivers i ζ (u l).val.toNNReal (u (l+1)).val.toNNReal ω

/-- Identification of the undamped fixed-frequency noise, including moving terminal mesh
indices. The only probabilistic inputs are the coupled equation and its Brownian drivers. -/
theorem cosineResidual_mesh_limit {d N T χ R ε Ω} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : Continuum d T χ R} {mode} (sys : Coupling (N := N) P c mode ε)
    (hd : 2 ≤ d) (hN : 2 ≤ N) (hχ : 0 ≤ χ) (hε : 0 < ε) (i : Fin N) (ζ : Space d) (a : ℝ)
    (t : Time T) (k : ℕ → ℕ) (hk : ∀ m, k m ≤ meshCells m) :
    ∀ᵐ ω ∂P, Tendsto (fun m =>
      let u := uniformNode t (meshCells m)
      cosineResidual c mode ε (fun j => sys.particle j ω) i ζ a (u (k m)) +
        sqrt 2*sineNoiseSum sys i ζ a u (k m) ω) atTop (𝓝 0) := by
  have hT := t.prop.1.trans t.prop.2
  obtain ⟨B,hB,hinc⟩ := scalar_particle_increments hd hN hT hχ hε sys ζ
  let f (z : Space d) := cos (a+inner ℝ ζ z)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hQ := quadratic_error_ae_zero sys hd hN hχ hε i ζ t hf (fun z => abs_cos_le_one _) k hk
  have hrem := taylor_majorant_ae_zero sys.drivers i ζ t hB
  filter_upwards [hinc,hQ,hrem] with ω hω hQω hRω
  let X := fun j => sys.particle j ω
  let x := phaseAt a ζ (X i)
  let b (r : ℝ) := inner ℝ ζ (driftAlong c mode ε X i r)
  let u (m : ℕ) := uniformNode t (meshCells m)
  let g (m l : ℕ) := projectedIncrement sys.drivers i ζ (u m l).val.toNNReal (u m (l+1)).val.toNNReal ω
  let bcell (m l : ℕ) := ∫ r in (u m l).val..(u m (l+1)).val,b r
  let cell (m l : ℕ) := (u m (l+1)).val-(u m l).val
  let Rm (m : ℕ) := ∑ l ∈ Finset.range (k m), phaseRemainder (x (u m l).val) (g m l) (bcell m l)
  let Im (m : ℕ) := (∑ l ∈ Finset.range (k m), sin (x (u m l).val)*bcell m l) -
    ∫ r in (0:ℝ)..(u m (k m)).val,sin (x r)*b r
  let Jm (m : ℕ) := (∑ l ∈ Finset.range (k m), cos (x (u m l).val)*cell m l) -
    ∫ r in (0:ℝ)..(u m (k m)).val,cos (x r)
  have hstep (m l : ℕ) := hω i (u m l) (u m (l+1)) (uniformNode_monotone t _ (Nat.le_succ l))
  have hxval (s : Time T) : x s.val = a+inner ℝ ζ (X i s) := by simp [x,phaseAt,atTime,s.prop]
  have hxstep (m l : ℕ) : x (u m (l+1)).val = x (u m l).val + (sqrt 2*g m l+bcell m l) := by
    rw [hxval,hxval]
    have h := (hstep m l).2.2
    change inner ℝ ζ (X i (u m (l+1))) - inner ℝ ζ (X i (u m l)) = _ at h
    dsimp only [g,bcell,b,X,u] at h ⊢
    linarith
  have hR : Tendsto Rm atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ hRω
    intro m
    let F (l : ℕ) := taylorMajorant sys.drivers i ζ (u m l).val.toNNReal (u m (l+1)).val.toNNReal
      B (t.val/meshCells m) ω
    calc
      _ ≤ ∑ l ∈ Finset.range (k m), |phaseRemainder (x (u m l).val) (g m l) (bcell m l)| := by
        exact norm_sum_le _ _
      _ ≤ ∑ l ∈ Finset.range (k m), F l := by
        apply Finset.sum_le_sum
        intro l hl
        apply phaseRemainder_bound
        have hle : (u m l).val ≤ (u m (l+1)).val := uniformNode_monotone t _ (Nat.le_succ l)
        have h := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (u m l).val) (b := (u m (l+1)).val) (f := b) (C := B) (fun r hr =>
            (hstep m l).2.1 r (by rw [uIoc_of_le hle] at hr; exact ⟨hr.1.le,hr.2⟩))
        rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hle)] at h
        simpa only [u,uniformNode_step t ((Finset.mem_range.mp hl).trans_le (hk m))] using h
      _ ≤ ∑ l ∈ Finset.range (meshCells m), F l := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (hk m))
        intro l _ _
        dsimp only [F,taylorMajorant]
        positivity [t.prop.1]
  let t₀ : Time T := ⟨0,le_rfl,hT⟩
  let tT : Time T := ⟨T,hT,le_rfl⟩
  have hall := hω i t₀ tT (show t₀ ≤ tT from hT)
  have hIb : IntegrableOn b (Icc 0 T) := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).1 hall.1
  have hb (r : ℝ) (hr : r ∈ Icc 0 T) : |b r| ≤ B := hall.2.1 r hr
  have hxm : Measurable x := measurable_const.add
    ((innerSL ℝ ζ).continuous.measurable.comp (measurable_atTime (X i)))
  have hbm : Measurable b := by
    have h := (measurable_particleDrift c hT mode ε X i).comp (measurable_id.prodMk (measurable_atTime (X i)))
    exact (innerSL ℝ ζ).continuous.measurable.comp h
  have hI₁ : IntegrableOn (fun r => sin (x r)*b r) (Icc 0 T) :=
    (integrableOn_const measure_Icc_lt_top.ne (C := B)).mono'
      ((hxm.sin.mul hbm).aestronglyMeasurable) ((ae_restrict_iff' measurableSet_Icc).2
        (ae_of_all _ fun r hr => by rw [Real.norm_eq_abs,abs_mul]; exact
          (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans (hb r hr)))
  have hI₂ : IntegrableOn (fun r => cos (x r)*1) (Icc 0 T) := by
    simp only [mul_one]
    exact (integrableOn_const measure_Icc_lt_top.ne (C := (1:ℝ))).mono'
      hxm.cos.aestronglyMeasurable (ae_of_all _ fun r => abs_cos_le_one _)
  have hI : Tendsto Im atTop (𝓝 0) := weighted_quadrature_tendsto t meshCells k meshCells_tendsto hk
    (continuous_sin.comp_continuousOn (continuousOn_phaseAt a ζ (X i))) hB hb hIb hI₁
  have hJ' := weighted_quadrature_tendsto t meshCells k meshCells_tendsto hk
    (continuous_cos.comp_continuousOn (continuousOn_phaseAt a ζ (X i))) (B := 1) zero_le_one
    (fun _ _ => le_of_eq (abs_of_pos zero_lt_one)) (integrableOn_const measure_Icc_lt_top.ne) hI₂
  have hJ : Tendsto Jm atTop (𝓝 0) := by
    simpa only [Jm,cell,u,x,intervalIntegral.integral_const,smul_eq_mul,mul_one,Function.comp_apply] using hJ'
  have hved (m l : ℕ) : (stepVariance ζ (u m) l:ℝ) = ‖ζ‖^2*cell m l := by
    have hh : (u m l).val ≤ (u m (l+1)).val := uniformNode_monotone t _ (Nat.le_succ l)
    unfold stepVariance
    rw [NNReal.coe_mul,coe_nndist,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hh)]
    rfl
  have hid (m : ℕ) : cosineResidual c mode ε X i ζ a (u m (k m)) +
      sqrt 2*sineNoiseSum sys i ζ a (u m) (k m) ω =
      Rm m - quadraticMeshSum sys i ζ (u m) f (k m) ω - Im m - ‖ζ‖^2*Jm m := by
    have h := cosine_grid_decomposition (fun l => x (u m l).val) (g m) (bcell m)
      (fun l => ‖ζ‖^2*cell m l) (k m) (fun l _ => hxstep m l)
    have hQeq : quadraticMeshSum sys i ζ (u m) f (k m) ω =
        ∑ l ∈ Finset.range (k m), cos (x (u m l).val)*((g m l)^2-‖ζ‖^2*cell m l) := by
      apply Finset.sum_congr rfl
      intro l _
      rw [hxval,← hved]
    simp only [Finset.sum_add_distrib, show ∀ l, cos (x (u m l).val)*(‖ζ‖^2*cell m l) =
      ‖ζ‖^2*(cos (x (u m l).val)*cell m l) from fun l => by ring, ← Finset.mul_sum] at h
    rw [hQeq]
    dsimp only [Rm,Im,Jm]
    change cos (x (u m (k m)).val)-cos (x 0)+(∫ r in (0:ℝ).._,sin (x r)*b r)+
      ‖ζ‖^2*(∫ r in (0:ℝ).._,cos (x r))+sqrt 2*(∑ l ∈ Finset.range (k m),
        sin (x (u m l).val)*g m l) = _
    rw [show (u m 0).val = 0 from uniformNode_zero _ _] at h
    linear_combination h
  simp_rw [show ∀ m, cosineResidual c mode ε (fun j => sys.particle j ω) i ζ a
    (uniformNode t (meshCells m) (k m)) + sqrt 2*sineNoiseSum sys i ζ a (uniformNode t (meshCells m)) (k m) ω =
      _ from hid]
  simpa only [zero_sub,sub_zero,mul_zero,neg_zero] using (((hR.sub hQω).sub hI).sub (hJ.const_mul (‖ζ‖^2)))

end ParabolicKS
