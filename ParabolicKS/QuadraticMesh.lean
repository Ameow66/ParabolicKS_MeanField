module

public import ParabolicKS.QuadraticError

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal

namespace ParabolicKS

private def meshTime {T} (s : ℝ≥0) (t : Time T) : Time (s:ℝ) :=
  ⟨min t.val s, le_min t.prop.1 s.coe_nonneg,min_le_right _ _⟩

private def readIncrement {d N T χ R S} (c : Continuum d T χ R) (mode : Convention) (ε : ℝ)
    (X : Fin N → Path d S) (i : Fin N) (ζ : Space d) (a b : Time S) :=
  ∑ j, ζ j*(((residual c mode ε X i b) j-(residual c mode ε X i a) j)/sqrt 2)

def stepVariance {d T} (ζ : Space d) (u : ℕ → Time T) (k : ℕ) : ℝ≥0 :=
  squaredWeight ‖ζ‖ * nndist (u (k+1)).val (u k).val

def quadraticMeshSum {d N T χ R ε Ω} [MeasurableSpace Ω] {P : Measure Ω}
    {c : Continuum d T χ R} {mode} (sys : Coupling (N := N) P c mode ε)
    (i : Fin N) (ζ : Space d) (u : ℕ → Time T) (f : Space d → ℝ) (k : ℕ) (ω : Ω) :=
  ∑ l ∈ Finset.range k, f (sys.particle i ω (u l))*
    ((projectedIncrement sys.drivers i ζ (u l).val.toNNReal (u (l+1)).val.toNNReal ω)^2-
      (stepVariance ζ u l:ℝ))

private def readQuadraticSum {d N T χ R} (c : Continuum d T χ R) (mode : Convention) (ε : ℝ)
    (i : Fin N) (ζ : Space d) (u : ℕ → Time T) (f : Space d → ℝ) (k : ℕ) (s : ℝ≥0)
    (X : Fin N → Path d (s:ℝ)) :=
  ∑ l ∈ Finset.range k, f (X i (meshTime s (u l)))*
    ((readIncrement c mode ε X i ζ (meshTime s (u l)) (meshTime s (u (l+1))))^2-(stepVariance ζ u l:ℝ))

section
variable {d N T χ R ε} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {c : Continuum d T χ R} {mode : Convention} (sys : Coupling (N := N) P c mode ε)

omit [IsProbabilityMeasure P] in
private theorem quadraticSum_on_prefix (hε : 0 ≤ ε) (i : Fin N) (ζ : Space d)
    (u : ℕ → Time T) (hu : Monotone u) (f : Space d → ℝ) (k : ℕ) (s : ℝ≥0)
    (hs : (s:ℝ) ≤ T) (hk : (u k).val ≤ s) :
    (fun ω => readQuadraticSum c mode ε i ζ u f k s (fun j => prefixPath hs (sys.particle j ω))) =ᵐ[P]
      quadraticMeshSum sys i ζ u f k := by
  have ht (l : ℕ) (hl : l ≤ k) : (meshTime s (u l)).val = (u l).val :=
    min_eq_left ((show (u l).val ≤ (u k).val from hu hl).trans hk)
  filter_upwards [particle_residual_prefix sys hε] with ω hω
  apply Finset.sum_congr rfl
  intro l hl
  have hl' : l < k := Finset.mem_range.mp hl
  have hx : prefixPath hs (sys.particle i ω) (meshTime s (u l)) = sys.particle i ω (u l) :=
    congrArg (sys.particle i ω) (Subtype.ext (ht _ hl'.le))
  simp only [hx,readIncrement,projectedIncrement,hω hs, ht l hl'.le, ht (l+1) hl',
    PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  congr 3
  apply Finset.sum_congr rfl
  intro j _
  have hp : sqrt 2 ≠ 0 := (sqrt_pos.2 (by norm_num)).ne'
  field_simp
  ring

local instance pathMeasQ (d : ℕ) (S : ℝ) : MeasurableSpace (Path d S) := borel _
local instance pathBorelQ (d : ℕ) (S : ℝ) : BorelSpace (Path d S) := ⟨rfl⟩

private theorem measurable_readQ (hd : 2 ≤ d) (hN : 2 ≤ N) (hT : 0 ≤ T) (hχ : 0 ≤ χ) (hε : 0 < ε)
    (i : Fin N) (ζ : Space d) (u : ℕ → Time T) {f : Space d → ℝ} (hf : Measurable f) (k : ℕ)
    (s : ℝ≥0) : Measurable (readQuadraticSum c mode ε i ζ u f k s) := by
  have hres (t : Time (s:ℝ)) (j : Fin d) : Measurable
      (fun X => (residual c mode ε X i t) j) :=
    ((PiLp.continuous_apply 2 _ j).comp (continuous_residual_path hd hN hT hχ hε c mode i t)).measurable
  have hInc (a b : Time (s:ℝ)) :
      Measurable (fun X => readIncrement c mode ε X i ζ a b) :=
    Finset.measurable_fun_sum _ (fun j _ => measurable_const.mul (((hres b j).sub (hres a j)).div_const _))
  apply Finset.measurable_fun_sum; intro l _
  exact (hf.comp (((continuous_eval_const _).comp (continuous_apply i)).measurable)).mul
    (((hInc _ _).pow_const (2:ℕ)).sub_const _)

/-- Quadratic-variation error for an actual particle with an adapted bounded weight.
The right side contains the sum of *squared* step variances. -/
theorem quadraticMeshSum_L2 (hd : 2 ≤ d) (hN : 2 ≤ N) (hχ : 0 ≤ χ) (hε : 0 < ε)
    (i : Fin N) (ζ : Space d) (u : ℕ → Time T) (hu : Monotone u) {f : Space d → ℝ}
    (hf : Measurable f) (hf1 : ∀ x, |f x| ≤ 1) (k : ℕ) :
    Integrable (fun ω => (quadraticMeshSum sys i ζ u f k ω)^2) P ∧
      (∫ ω, (quadraticMeshSum sys i ζ u f k ω)^2 ∂P) ≤
        (2*(∫ z : ℝ, |z|^4 ∂gaussianReal 0 1)+2)*∑ l ∈ Finset.range k,
          (‖ζ‖^2 * ((u (l+1)).val-(u l).val))^2 := by
  induction k with
  | zero => simp [quadraticMeshSum]
  | succ k ih =>
    let s := (u k).val.toNNReal
    let t := (u (k+1)).val.toNNReal
    have hs : (s:ℝ) = (u k).val := Real.coe_toNNReal _ (u k).prop.1
    have ht : (t:ℝ) = (u (k+1)).val := Real.coe_toNNReal _ (u (k+1)).prop.1
    have hst' : (u k).val ≤ (u (k+1)).val := hu (Nat.le_succ k)
    have hst : s ≤ t := Real.toNNReal_le_toNNReal hst'
    have hsT : (s:ℝ) ≤ T := hs ▸ (u k).prop.2
    let X := fun ω j => prefixPath hsT (sys.particle j ω)
    let G := projectedIncrement sys.drivers i ζ s t
    let v := stepVariance ζ u k
    have hv : (v:ℝ) = ‖ζ‖^2*((u (k+1)).val-(u k).val) := by
      change ((squaredWeight ‖ζ‖ * nndist (u (k+1)).val (u k).val : ℝ≥0):ℝ) = _
      rw [NNReal.coe_mul,coe_nndist,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hst')]
      rfl
    have hG : HasLaw G (gaussianReal 0 v) P := by
      dsimp only [G,v,stepVariance]
      simpa only [hs,ht] using projectedIncrement_law sys.drivers i ζ s t
    have hind : IndepFun X G P := by
      have h := particle_prefix_indep_increment hd hN hχ hε sys s (t-s) hsT
      rw [add_tsub_cancel_of_le hst] at h
      exact h.comp measurable_id (show Measurable (fun y : (Fin N × Fin d → ℝ) => ∑ j, ζ j*y (i,j)) by fun_prop)
    let inc : C(Time (s:ℝ),Time T) := ⟨fun a => ⟨a.val,a.prop.1,a.prop.2.trans hsT⟩,
      continuous_subtype_val.subtype_mk _⟩
    have hX : AEMeasurable X P := .of_eval fun j =>
      (ContinuousMap.continuous_precomp (Z := Space d) inc).measurable.comp_aemeasurable (sys.particle_meas j)
    let a := readQuadraticSum c mode ε i ζ u f k s
    let F (Y : Fin N → Path d (s:ℝ)) := f (Y i (meshTime s (u k)))
    have hF : Measurable F := hf.comp (((continuous_eval_const _).comp (continuous_apply i)).measurable)
    have he := quadraticSum_on_prefix sys hε.le i ζ u hu f k s hsT hs.ge
    have hea : (fun ω => (a (X ω))^2) =ᵐ[P] fun ω => (quadraticMeshSum sys i ζ u f k ω)^2 :=
      he.pow_const _
    have H := centered_square_step hind hX hG (measurable_readQ hd hN (s.coe_nonneg.trans hsT) hχ hε
      i ζ u hf k s) hF (fun Y => hf1 _) (ih.1.congr hea.symm)
    have he' : (fun ω => (a (X ω)+F (X ω)*((G ω)^2-(v:ℝ)))^2) =ᵐ[P]
        fun ω => (quadraticMeshSum sys i ζ u f (k+1) ω)^2 := by
      filter_upwards [he] with ω hω
      have hx : X ω i (meshTime s (u k)) = sys.particle i ω (u k) :=
        congrArg (sys.particle i ω) (Subtype.ext (min_eq_left hs.ge))
      change (readQuadraticSum _ _ _ _ _ _ _ _ _ _+f (X ω i (meshTime s (u k)))*_)^2 = _
      rw [hω,hx]
      simp [quadraticMeshSum,Finset.sum_range_succ,v,G,s,t]
    refine ⟨H.1.congr he', ?_⟩
    rw [← integral_congr_ae he',Finset.sum_range_succ,mul_add]
    refine H.2.trans (add_le_add ?_ ?_)
    · exact (integral_congr_ae hea).le.trans ih.2
    · rw [hv]

end
end ParabolicKS
