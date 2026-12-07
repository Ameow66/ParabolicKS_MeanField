module

public import ParabolicKS.PredictableStep

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace ParabolicKS

/-- No crossing of the upper barrier at any of the mesh nodes 0,…,k. -/
def belowBarrier {Ω : Type*} (Z : ℕ → Ω → ℝ≥0∞) (a : ℝ≥0∞) (k : ℕ) : Set Ω :=
  {ω | ∀ j ≤ k, Z j ω < a}

private theorem belowBarrier_succ {Ω : Type*} (Z : ℕ → Ω → ℝ≥0∞) (a : ℝ≥0∞) (k : ℕ) :
    belowBarrier Z a (k+1) = belowBarrier Z a k ∩ {ω | Z (k+1) ω < a} := by
  ext ω
  change (∀ j ≤ k+1, Z j ω < a) ↔ (∀ j ≤ k, Z j ω < a) ∧ Z (k+1) ω < a
  exact ⟨fun h => ⟨fun j hj => h j (by omega), h _ le_rfl⟩, fun ⟨h,h'⟩ j hj => by
    rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · exact h'
    · exact h j (by omega)⟩

theorem nullMeasurableSet_belowBarrier {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℕ → Ω → ℝ≥0∞} (hZ : ∀ j, AEMeasurable (Z j) P) (a : ℝ≥0∞) (k : ℕ) :
    NullMeasurableSet (belowBarrier Z a k) P := by
  induction k with
  | zero =>
    simpa [belowBarrier] using nullMeasurableSet_lt (hZ 0) (aemeasurable_const (b := a))
  | succ k ih =>
    rw [belowBarrier_succ]
    exact ih.inter (nullMeasurableSet_lt (hZ _) aemeasurable_const)

theorem measurableSet_belowBarrier {Ω : Type*} [MeasurableSpace Ω]
    {Z : ℕ → Ω → ℝ≥0∞} (hZ : ∀ j, Measurable (Z j)) (a : ℝ≥0∞) (k : ℕ) :
    MeasurableSet (belowBarrier Z a k) := by
  induction k with
  | zero => simpa [belowBarrier] using measurableSet_lt (hZ 0) (measurable_const (a := a))
  | succ k ih =>
    rw [belowBarrier_succ]
    exact ih.inter (measurableSet_lt (hZ _) measurable_const)

/-- The finite-mesh maximal inequality uses only a one-step bound tested on the
surviving paths. No factor equal to the number of grid points is lost. -/
theorem mesh_maximal_inequality {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (Z : ℕ → Ω → ℝ≥0∞) (a : ℝ≥0∞) (n : ℕ)
    (hm : ∀ k ≤ n, NullMeasurableSet (belowBarrier Z a k) P)
    (hstep : ∀ k < n, (∫⁻ ω in belowBarrier Z a k, Z (k+1) ω ∂P) ≤
      ∫⁻ ω in belowBarrier Z a k, Z k ω ∂P) :
    a*P {ω | ∃ k ≤ n, a ≤ Z k ω} ≤ ∫⁻ ω, Z 0 ω ∂P := by
  classical
  let V (k : ℕ) := (belowBarrier Z a k).piecewise (Z k) (fun _ => a)
  have hi (k : ℕ) (hk : k ≤ n) : (∫⁻ ω, V k ω ∂P) ≤ ∫⁻ ω, Z 0 ω ∂P := by
    induction k with
    | zero =>
      apply lintegral_mono
      intro ω
      by_cases h : ω ∈ belowBarrier Z a 0
      · simp [V,h]
      · simpa [V,h] using (show a ≤ Z 0 ω by simpa [belowBarrier] using h)
    | succ k ih =>
      have hk' : k < n := by omega
      refine le_trans ?_ (ih hk'.le)
      calc
        _ ≤ ∫⁻ ω, (belowBarrier Z a k).piecewise (Z (k+1)) (fun _ => a) ω ∂P := by
          apply lintegral_mono
          intro ω
          by_cases h : ω ∈ belowBarrier Z a k
          · by_cases h' : Z (k+1) ω < a
            · simp [V,belowBarrier_succ,h,h']
            · simpa [V,belowBarrier_succ,h,h'] using le_of_not_gt h'
          · simp [V,belowBarrier_succ,h]
        _ ≤ _ := by
          simp only [V,lintegral_piecewise (hm k hk'.le)]
          exact add_le_add (hstep k hk') le_rfl
  have he : {ω | ∃ k ≤ n, a ≤ Z k ω} = (belowBarrier Z a n)ᶜ := by
    ext ω
    simp [belowBarrier]
  rw [he,← lintegral_indicator_const₀ (hm n le_rfl).compl a]
  refine (lintegral_mono ?_).trans (hi n le_rfl)
  intro ω
  by_cases h : ω ∈ belowBarrier Z a n <;> simp [V,h]

def expWeight (x : ℝ) := ENNReal.ofReal (Real.exp x)

theorem expWeight_add (x y : ℝ) : expWeight (x+y) = expWeight x*expWeight y := by
  simp [expWeight,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]

@[simp] theorem expWeight_zero : expWeight 0 = 1 := by simp [expWeight]

/-- Convert a tested exponential-increment estimate into a maximal Chernoff inequality.
V is the deterministic cumulative compensator, expressed in the exponent's units. -/
theorem compensated_mesh_max {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (M : ℕ → Ω → ℝ) (V : ℕ → ℝ) (θ z : ℝ) (n : ℕ)
    (hM : ∀ k, AEMeasurable (M k) P) (hM0 : ∀ ω, M 0 ω = 0) (hV0 : V 0 = 0)
    (hstep : ∀ k < n,
      let Z := fun j ω => expWeight (θ*M j ω - V j)
      let W := (belowBarrier Z (expWeight z) k).indicator (Z k)
      (∫⁻ ω, W ω*expWeight (θ*(M (k+1) ω-M k ω)) ∂P) ≤
        (∫⁻ ω, W ω ∂P)*expWeight (V (k+1)-V k)) :
    expWeight z*P {ω | ∃ k ≤ n, z ≤ θ*M k ω - V k} ≤ 1 := by
  classical
  let Z (j : ℕ) (ω : Ω) := expWeight (θ*M j ω - V j)
  let a := expWeight z
  have hmZ (j : ℕ) : AEMeasurable (Z j) P :=
    (aemeasurable_const.mul (hM j) |>.sub_const _ |>.exp).ennreal_ofReal
  have he {x y : ℝ} : expWeight x ≤ expWeight y ↔ x ≤ y := by
    rw [expWeight,expWeight,ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le,Real.exp_le_exp]
  have hset : {ω | ∃ k ≤ n, z ≤ θ*M k ω - V k} = {ω | ∃ k ≤ n, a ≤ Z k ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq,Z,a,he]
  rw [hset]
  have h := mesh_maximal_inequality Z a n (fun k _ => nullMeasurableSet_belowBarrier hmZ a k)
  have h0 : (∫⁻ ω, Z 0 ω ∂P) = 1 := by simp [Z,hM0,hV0]
  rw [← h0]
  apply h
  intro k hk
  let A := belowBarrier Z a k
  let W := A.indicator (Z k)
  let q := V (k+1)-V k
  let D (ω : Ω) := expWeight (θ*(M (k+1) ω-M k ω))
  have hA := nullMeasurableSet_belowBarrier hmZ a k
  have hstep' : (∫⁻ ω, W ω*D ω ∂P) ≤ (∫⁻ ω, W ω ∂P)*expWeight q := hstep k hk
  rw [← lintegral_indicator₀ hA,← lintegral_indicator₀ hA]
  calc
    _ = ∫⁻ ω, (W ω*D ω)*expWeight (-q) ∂P := by
      apply lintegral_congr
      intro ω
      by_cases hω : ω ∈ A
      · change A.indicator (Z (k+1)) ω = _ 
        simp only [W,indicator_of_mem hω,Z,D,← expWeight_add]
        congr 1
        dsimp only [q]
        ring
      · change A.indicator (Z (k+1)) ω = _
        simp [W,hω]
    _ = (∫⁻ ω, W ω*D ω ∂P)*expWeight (-q) :=
      lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ ≤ ((∫⁻ ω, W ω ∂P)*expWeight q)*expWeight (-q) := by gcongr
    _ = _ := by rw [mul_assoc,← expWeight_add,add_neg_cancel,expWeight_zero,mul_one]

end ParabolicKS
