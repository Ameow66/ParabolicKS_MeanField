module

public import ParabolicKS.QuadraticMesh
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

namespace ParabolicKS

/-- Taylor's bound is uniform in the old phase and holds for either sign of the increment. -/
theorem cosine_remainder (x h : ℝ) :
    |cos (x+h)-cos x+sin x*h+cos x*h^2/2| ≤ |h|^3/6 := by
  by_cases hh : h = 0
  · simp [hh]
  have hne : x ≠ x+h := by intro he; apply hh; linarith
  let I := uIcc x (x+h)
  have hwithin (n : ℕ) : iteratedDerivWithin n cos I x = iteratedDeriv n cos x :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne) contDiff_cos.contDiffAt left_mem_uIcc
  obtain ⟨y,_,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hne
    (f := cos) contDiff_cos.contDiffOn
  have heval : taylorWithinEval cos 2 I x (x+h) = cos x-sin x*h-cos x*h^2/2 := by
    rw [show (2:ℕ) = 1+1 by rfl,taylorWithinEval_succ,taylorWithinEval_succ,hwithin,hwithin]
    norm_num [iteratedDeriv_succ,Real.deriv_cos,Real.deriv_sin,deriv.neg']
    ring
  have hthird : iteratedDeriv 3 cos y = sin y := by
    rw [show (3:ℕ) = 2*1+1 by decide,Real.iteratedDeriv_odd_cos]
    simp
  change cos (x+h)-taylorWithinEval cos 2 I x (x+h) = iteratedDeriv 3 cos y*((x+h)-x)^3/(Nat.factorial 3:ℝ) at he
  rw [heval,hthird] at he
  norm_num at he
  rw [show cos (x+h)-cos x+sin x*h+cos x*h^2/2 = sin y*h^3/6 by linarith,abs_div,abs_mul,abs_pow]
  rw [abs_of_pos (by norm_num : (0:ℝ)<6)]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left
    (pow_nonneg (abs_nonneg h) 3) (abs_sin_le_one y)) (by norm_num)

/-- Keep the quadratic Brownian piece, leaving only cubic Brownian terms and
terms containing at least one bounded-variation increment. -/
theorem cosine_split_remainder (x w b : ℝ) :
    |cos (x+(w+b))-cos x+sin x*(w+b)+cos x*w^2/2| ≤
      |w+b|^3/6 + |w| * |b| + b^2/2 := by
  let H := cos (x+(w+b))-cos x+sin x*(w+b)+cos x*(w+b)^2/2
  have he : cos (x+(w+b))-cos x+sin x*(w+b)+cos x*w^2/2 =
      H - cos x*(w*b+b^2/2) := by dsimp [H]; ring
  rw [he]
  calc
    _ ≤ |H|+|cos x*(w*b+b^2/2)| := abs_sub _ _
    _ ≤ |w+b|^3/6 + (|w| * |b|+b^2/2) := by
      apply add_le_add (cosine_remainder x (w+b))
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one x)).trans ?_
      calc
        _ ≤ |w*b| + |b^2/2| := abs_add_le _ _
        _ = _ := by rw [abs_mul,abs_of_nonneg (show 0 ≤ b^2/2 by positivity)]
    _ = _ := by ring

theorem particle_increment_equation {d N T χ R ε Ω} [MeasurableSpace Ω] {P : Measure Ω}
    {c : Continuum d T χ R} {mode} (hd : 2 ≤ d) (hN : 2 ≤ N) (hT : 0 ≤ T)
    (hχ : 0 ≤ χ) (hε : 0 < ε) (sys : Coupling (N := N) P c mode ε) :
    ∀ᵐ ω ∂P, ∀ i (s t : Time T), s ≤ t →
      sys.particle i ω t-sys.particle i ω s =
        sqrt 2 • (sys.drivers.motion i t.val.toNNReal ω - sys.drivers.motion i s.val.toNNReal ω) +
        ∫ r in s.val..t.val, driftAlong c mode ε (fun j => sys.particle j ω) i r := by
  filter_upwards [sys.particle_eq] with ω hω i s t hst
  let b := driftAlong c mode ε (fun j => sys.particle j ω) i
  have hI := integrableOn_driftAlong hd hN hT hχ hε c mode (fun j => sys.particle j ω) i
  have hI' (a b' : ℝ) (ha : 0 ≤ a) (hab : a ≤ b') (hb : b' ≤ T) : IntervalIntegrable b volume a b' := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact hI.mono_set (fun r hr => ⟨ha.trans hr.1.le,hr.2.trans hb⟩)
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hI' 0 s.val le_rfl s.prop.1 s.prop.2) (hI' s.val t.val s.prop.1 hst t.prop.2)
  change (∫ r in (0:ℝ)..s.val, b r)+(∫ r in s.val..t.val,b r)=∫ r in (0:ℝ)..t.val,b r at he
  rw [hω i t,hω i s,smul_sub]
  change _+ (∫ r in (0:ℝ)..t.val,b r) - (_+(∫ r in (0:ℝ)..s.val,b r)) = _
  rw [← he]
  abel

theorem projectedIncrement_eq_inner {d N Ω} [MeasurableSpace Ω] {P : Measure Ω} {ρ₀}
    (D : Drivers d N P ρ₀) (i : Fin N) (ζ : Space d) (s t : ℝ≥0) (ω : Ω) :
    projectedIncrement D i ζ s t ω = inner ℝ ζ (D.motion i t ω-D.motion i s ω) := by
  simp [projectedIncrement, PiLp.inner_apply, RCLike.inner_apply, mul_comm]

/-- The scalar drift along one realization has bounded variation, separately from
the projected Brownian driver. Bounds here only need to be uniform at a fixed cutoff. -/
theorem scalar_particle_increments {d N T χ R ε Ω} [MeasurableSpace Ω] {P : Measure Ω}
    {c : Continuum d T χ R} {mode} (hd : 2 ≤ d) (hN : 2 ≤ N) (hT : 0 ≤ T)
    (hχ : 0 ≤ χ) (hε : 0 < ε) (sys : Coupling (N := N) P c mode ε) (ζ : Space d) :
    ∃ B ≥ (0:ℝ), ∀ᵐ ω ∂P, ∀ i (s t : Time T), s ≤ t →
      let b := fun r => inner ℝ ζ (driftAlong c mode ε (fun j => sys.particle j ω) i r)
      IntervalIntegrable b volume s.val t.val ∧
      (∀ r ∈ Icc s.val t.val, |b r| ≤ B) ∧
      (inner ℝ ζ (sys.particle i ω t)-inner ℝ ζ (sys.particle i ω s) =
        sqrt 2*projectedIncrement sys.drivers i ζ s.val.toNNReal t.val.toNNReal ω +
          ∫ r in s.val..t.val, b r) := by
  obtain ⟨K,_,hK,_,h⟩ := particleDrift_bounds hd hN hT hχ hε c
  refine ⟨‖ζ‖*K, by positivity, ?_⟩
  filter_upwards [particle_increment_equation hd hN hT hχ hε sys] with ω hω i s t hst
  let F := driftAlong c mode ε (fun j => sys.particle j ω) i
  have hI : IntervalIntegrable F volume s.val t.val := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (show s.val ≤ t.val from hst)]
    exact (integrableOn_driftAlong hd hN hT hχ hε c mode _ i).mono_set
      (fun r hr => ⟨s.prop.1.trans hr.1.le,hr.2.trans t.prop.2⟩)
  let L := innerSL ℝ ζ
  constructor
  · exact ⟨L.integrable_comp hI.1,L.integrable_comp hI.2⟩
  constructor
  · intro r hr
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((h mode (fun j => sys.particle j ω) (fun j => sys.particle j ω) i r
        ⟨s.prop.1.trans hr.1,hr.2.trans t.prop.2⟩).1) (norm_nonneg _))
  · rw [← inner_sub_right,hω i s t hst,inner_add_right,real_inner_smul_right,projectedIncrement_eq_inner]
    exact congrArg (_+·) (L.intervalIntegral_comp_comm hI).symm

end ParabolicKS
