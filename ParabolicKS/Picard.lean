module

public import ParabolicKS.AdaptedPaths
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter Function
open scoped Topology NNReal

namespace ParabolicKS

attribute [local instance] pathMeas pathBorel

/-- Deterministic path solver for an integrable drift Lipschitz in the past
supremum norm. The resulting solution is a Borel function of the additive driver. -/
theorem measurable_volterra_solver {d N : ℕ} {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    (b : (Fin N → Path d T) → Fin N → ℝ → Space d)
    (hi : ∀ X i, IntegrableOn (b X i) (Icc 0 T))
    (hlip : ∀ X Y i (t : Time T) (A : ℝ), 0 ≤ A →
      (∀ j (s : Time T), s.val ≤ t.val → ‖X j s-Y j s‖ ≤ A) → ‖b X i t.val-b Y i t.val‖ ≤ L*A) :
    ∃ S : (Fin N → Path d T) → Fin N → Path d T, Measurable S ∧
      ∀ W X, X = S W ↔ ∀ i (t : Time T), X i t = W i t+∫ r in (0:ℝ)..t.val, b X i r := by
  let E := Fin N → Path d T
  let J (X : E) (i : Fin N) : Path d T := ⟨fun t => ∫ r in (0:ℝ)..t.val, b X i r,by
    have H := hi X i
    rw [← uIcc_of_le hT] at H
    have hc := intervalIntegral.continuousOn_primitive_interval H
    rw [uIcc_of_le hT] at hc
    exact continuousOn_iff_continuous_domRestrict.mp hc⟩
  have hI X i (t : Time T) : IntervalIntegrable (b X i) volume 0 t.val := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t.prop.1]
    exact (hi X i).mono_set (fun r hr => ⟨hr.1.le,hr.2.trans t.prop.2⟩)
  let w (t : ℝ) := exp ((2*L+1)*t)
  have hk : 0 < 2*L+1 := by linarith
  have hw : Monotone w := fun s t hst => exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst hk.le)
  have hwc : Continuous w := by dsimp [w]; fun_prop
  have hgain (t : ℝ) : L*(∫ r in (0:ℝ)..t, w r) ≤ w t/2 := by
    unfold w
    rw [intervalIntegral.integral_comp_mul_left exp hk.ne',mul_zero,integral_exp,exp_zero,smul_eq_mul]
    have hf : L/(2*L+1) ≤ 1/2 := (div_le_iff₀ hk).2 (by linarith)
    calc
      _ = L/(2*L+1)*(exp ((2*L+1)*t)-1) := by ring
      _ ≤ L/(2*L+1)*exp ((2*L+1)*t) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hf (exp_pos ((2*L+1)*t)).le]
  have hpoint (X Y : E) (i : Fin N) (t : Time T) : ‖X i t-Y i t‖ ≤ dist X Y := by
    rw [← dist_eq_norm]; exact (ContinuousMap.dist_apply_le_dist (f := X i) (g := Y i) t).trans (dist_le_pi_dist X Y i)
  have hsingle (X Y : E) (A : ℝ) (hA : 0 ≤ A) (he : ∀ j (s : Time T), ‖X j s-Y j s‖ ≤ A*w s.val)
      (i : Fin N) (t : Time T) : ‖J X i t-J Y i t‖ ≤ (A/2)*w t.val := by
    have hpt (r : ℝ) (hr : r ∈ Ioc 0 t.val) : ‖b X i r-b Y i r‖ ≤ (A*L)*w r := by
      let r' : Time T := ⟨r,hr.1.le,hr.2.trans t.prop.2⟩
      have H := hlip X Y i r' (A*w r) (mul_nonneg hA (exp_pos _).le) (fun j s hs =>
        (he j s).trans (mul_le_mul_of_nonneg_left (hw hs) hA))
      exact H.trans_eq (by ring)
    have H := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) t.prop.1 (ae_of_all _ hpt)
      ((hwc.intervalIntegrable _ _).const_mul (A*L))
    rw [intervalIntegral.integral_sub (hI X i t) (hI Y i t),intervalIntegral.integral_const_mul,mul_assoc] at H
    exact H.trans ((mul_le_mul_of_nonneg_left (hgain t.val) hA).trans_eq (by ring))
  let P (W X : E) : E := W+J X
  have hh (X Y : E) (i : Fin N) (t : Time T) : ‖X i t-Y i t‖ ≤ dist X Y*w t.val :=
    (hpoint X Y i t).trans (le_mul_of_one_le_right dist_nonneg (one_le_exp (mul_nonneg hk.le t.prop.1)))
  have hiter (W X Y : E) (n : ℕ) : ∀ i (t : Time T),
      ‖((P W)^[n] X) i t-((P W)^[n] Y) i t‖ ≤ (dist X Y*(1/2:ℝ)^n)*w t.val := by
    induction n with
    | zero => simpa only [iterate_zero_apply,pow_zero,mul_one] using hh X Y
    | succ n ih =>
      intro i t
      rw [iterate_succ_apply',iterate_succ_apply']
      change ‖(W i t+_)-(W i t+_)‖ ≤ _
      rw [add_sub_add_left_eq_sub]
      exact (hsingle _ _ _ (by positivity) ih i t).trans_eq (by rw [pow_succ]; ring)
  have hdist {X Y : E} {C : ℝ} (hC : 0 ≤ C) (h : ∀ i (t : Time T), ‖X i t-Y i t‖ ≤ C) : dist X Y ≤ C := by
    apply (dist_pi_le_iff hC).mpr
    intro i
    apply (ContinuousMap.dist_le hC).mpr
    intro t; rw [dist_eq_norm]; exact h i t
  have hLipJ : LipschitzWith ⟨w T/2,by dsimp [w]; positivity⟩ J := by
    apply LipschitzWith.of_dist_le_mul; intro X Y
    change dist (J X) (J Y) ≤ (w T/2)*dist X Y
    apply hdist (mul_nonneg (div_nonneg (exp_pos _).le (by norm_num)) dist_nonneg)
    intro i t
    exact (hsingle X Y _ dist_nonneg (hh X Y) i t).trans ((mul_le_mul_of_nonneg_left (hw t.prop.2)
      (by positivity : 0 ≤ dist X Y/2)).trans_eq (by ring))
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const (w T)
  obtain ⟨n,hn⟩ : ∃ n : ℕ, (1/2:ℝ)^n*w T < 1 := by
    exact ((show Tendsto (fun n : ℕ => (1/2:ℝ)^n*w T) atTop (𝓝 0) by simpa using hlim).eventually_lt_const (by norm_num)).exists
  let k : ℝ≥0 := ⟨(1/2:ℝ)^n*w T,by dsimp [w]; positivity⟩
  have hcontr (W : E) : ContractingWith k ((P W)^[n]) := by
    refine ⟨hn,LipschitzWith.of_dist_le_mul (fun X Y => ?_)⟩
    apply hdist (mul_nonneg k.coe_nonneg dist_nonneg)
    intro i t
    apply (hiter W X Y n i t).trans
    exact (mul_le_mul_of_nonneg_left (hw t.prop.2) (by positivity : 0 ≤ dist X Y*(1/2:ℝ)^n)).trans_eq (by
      change (dist X Y*(1/2:ℝ)^n)*w T=((1/2:ℝ)^n*w T)*dist X Y
      ring)
  let f (X : E) : E := X-J X
  have hf : Continuous f := continuous_id.sub hLipJ.continuous
  have hequiv (X W : E) : f X = W ↔ IsFixedPt (P W) X := by
    change X-J X = W ↔ W+J X=X
    constructor <;> intro H <;> linear_combination (norm := abel) -H
  have hsurj : Surjective f := fun W => ⟨_,(hequiv _ _).mpr (hcontr W).isFixedPt_fixedPoint_iterate⟩
  have hinj : Injective f := by
    intro X Y he
    let W := f Y
    have hx : IsFixedPt (P W) X := (hequiv X W).mp he
    have hy : IsFixedPt (P W) Y := (hequiv Y W).mp rfl
    exact (hcontr W).fixedPoint_unique' (hx.iterate n) (hy.iterate n)
  obtain ⟨S,hS,hleft⟩ := (hf.measurable.measurableEmbedding hinj).exists_measurable_extend
    (measurable_id (α := E)) (fun _ => ⟨0⟩)
  refine ⟨S,hS,?_⟩
  intro W X
  obtain ⟨Y,hY⟩ := hsurj W
  have he : S W = Y := hY ▸ congrFun hleft Y
  rw [he,← hinj.eq_iff,hY,hequiv]
  constructor
  · intro H i t
    exact (congrArg (fun Z : E => Z i t) H).symm
  · intro H
    funext i; ext1 t
    exact (H i t).symm

end ParabolicKS
