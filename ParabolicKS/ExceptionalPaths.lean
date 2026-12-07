module

public import ParabolicKS.FluctuationMoment
public import ParabolicKS.MomentTail

@[expose] public section
noncomputable section
open Real MeasureTheory
open scoped ENNReal

namespace ParabolicKS

/-- Convert the good-event estimate and the deterministic polynomial bound on all
paths to a single polynomial function of the normalised fluctuation. -/
theorem exceptional_path_bound {n r u m θ G B Z E : ℝ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hexp : u+r ≤ r*m) (hθ : 0 < θ) (hG : 0 ≤ G) (hB : 0 ≤ B) (hZ : 1 ≤ Z)
    (hgood : n^(-r)*Z ≤ θ → E ≤ G*(n^(-r)*Z)) (hcrude : E ≤ B*n^u) :
    E ≤ (G+B*(θ⁻¹)^m)*n^(-r)*Z^m := by
  have hn₀ : 0 < n := by linarith
  have hZ₀ : 0 ≤ Z := by linarith
  have hm₀ : 0 ≤ m := by linarith
  have hG' : G ≤ G+B*(θ⁻¹)^m := le_add_of_nonneg_right (by positivity)
  have hB' : B*(θ⁻¹)^m ≤ G+B*(θ⁻¹)^m := le_add_of_nonneg_left hG
  by_cases hg : n^(-r)*Z ≤ θ
  · have hZm : Z ≤ Z^m := by simpa only [Real.rpow_one] using rpow_le_rpow_of_exponent_le hZ hm
    exact (hgood hg).trans ((le_of_eq (mul_assoc G _ _).symm).trans
      (mul_le_mul (mul_le_mul_of_nonneg_right hG' (rpow_nonneg hn₀.le _)) hZm hZ₀ (by positivity)))
  · have hlarge : 1 ≤ θ⁻¹*(n^(-r)*Z) := by
      rw [inv_mul_eq_div,one_le_div hθ]; exact (lt_of_not_ge hg).le
    have hlarge' := Real.one_le_rpow hlarge hm₀
    have hsc : n^u*(n^(-r))^m ≤ n^(-r) := by
      rw [← rpow_mul hn₀.le,← rpow_add hn₀]
      apply rpow_le_rpow_of_exponent_le hn
      linarith
    calc
      E ≤ B*n^u := hcrude
      _ ≤ (B*n^u)*(θ⁻¹*(n^(-r)*Z))^m := le_mul_of_one_le_right (by positivity) hlarge'
      _ = (B*(θ⁻¹)^m)*(n^u*(n^(-r))^m)*Z^m := by
        rw [mul_rpow (inv_nonneg.mpr hθ.le) (by positivity),mul_rpow (rpow_nonneg hn₀.le _) hZ₀]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hB' hsc (by positivity) (by positivity)) (rpow_nonneg hZ₀ _)

theorem fluctuation_finite {d N T χ R ε h Ω} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : Continuum d T χ R} {mode} (sys : Coupling (N := N) P c mode ε)
    (hd : 2 ≤ d) (hN : 2 ≤ N) (hT : 0 < T) (hχ : 0 ≤ χ) (hε : 0 < ε) (hh : 0 < h) (hh₁ : h ≤ 1) :
    ∀ᵐ ω ∂P, fluctuationSize c mode ε h (fun i => sys.particle i ω) (fun i => sys.drivers.initial i ω) ≠ ⊤ := by
  let F ω := fluctuationSize c mode ε h (fun i => sys.particle i ω) (fun i => sys.drivers.initial i ω)
  have hF : AEMeasurable F P := fluctuationSize_aemeasurable sys hd hN hT.le hχ hε h
  obtain ⟨C,hC,H⟩ := fluctuation_moment (p := (2:ℝ)) hd hT (by norm_num)
  have h := H sys hN hχ hε hh hh₁
  have hfin : (∫⁻ ω,(F ω)^(2:ℝ) ∂P) ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) h
  filter_upwards [ae_lt_top' (hF.pow_const (2:ℝ)) hfin] with ω hω
  change F ω ≠ ⊤
  intro he
  simp only [he,ENNReal.top_rpow_of_pos (by norm_num : (0:ℝ)<2),lt_self_iff_false] at hω

theorem normalised_fluctuation_moment {d : ℕ} {T p Q J : ℝ} (hd : 2 ≤ d) (hT : 0 < T)
    (hp : 1 < p) (hQ : 0 ≤ Q) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {N χ R ε h Ω} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {c : Continuum d T χ R} {mode} (sys : Coupling (N := N) P c mode ε)
      (_ : 2 ≤ N) (_ : 0 ≤ χ) (_ : 0 < ε) (_ : 0 < h) (_ : h ≤ 1) {v : ℝ} (_ : 0 ≤ v),
      v*fluctuationScale d N h ≤ J →
      (∫⁻ ω, (ENNReal.ofReal (Q+v*(fluctuationSize c mode ε h (fun i => sys.particle i ω)
          (fun i => sys.drivers.initial i ω)).toReal))^p ∂P) ≤ C := by
  obtain ⟨M,hM,H⟩ := fluctuation_moment hd hT hp
  let C := (2:ℝ≥0∞)^p*(ENNReal.ofReal Q^p+M*ENNReal.ofReal J^p)
  refine ⟨C,by dsimp [C]; finiteness,?_⟩
  intro N χ R ε h Ω _ P _ c mode sys hN hχ hε hh hh₁ v hv hsc
  let F ω := fluctuationSize c mode ε h (fun i => sys.particle i ω) (fun i => sys.drivers.initial i ω)
  have hF : AEMeasurable F P := fluctuationSize_aemeasurable sys hd hN hT.le hχ hε h
  let V ω := ENNReal.ofReal v*F ω
  have hV : AEMeasurable V P := aemeasurable_const.mul hF
  have hp₀ : 0 ≤ p := by linarith
  have hpt ω : ENNReal.ofReal (Q+v*(F ω).toReal) ≤ ENNReal.ofReal Q+V ω := by
    rw [ENNReal.ofReal_add hQ (by positivity),ENNReal.ofReal_mul hv]
    exact add_le_add le_rfl (mul_le_mul_right ENNReal.ofReal_toReal_le _)
  apply (lintegral_mono (μ := P) (fun ω => ENNReal.rpow_le_rpow (hpt ω) hp₀)).trans
  apply (sum_lintegral_power (aemeasurable_const (b := ENNReal.ofReal Q)) hV hp₀).trans
  simp only [V,ENNReal.mul_rpow_of_nonneg _ _ hp₀,lintegral_const,measure_univ,mul_one]
  rw [lintegral_const_mul'' _ (hF.pow_const p)]
  apply mul_le_mul_right
  apply add_le_add le_rfl
  apply (mul_le_mul_right (H sys hN hχ hε hh hh₁) (ENNReal.ofReal v^p)).trans
  rw [mul_left_comm,← ENNReal.mul_rpow_of_nonneg _ _ hp₀,← ENNReal.ofReal_mul hv]
  exact mul_le_mul_right (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hsc) hp₀) M

end ParabolicKS
