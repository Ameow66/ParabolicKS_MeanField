module

public import ParabolicKS.MainTheorem

@[expose] public section
noncomputable section
open Real MeasureTheory Set Filter
open scoped ENNReal Topology

namespace ParabolicKS

theorem general_cutoff_scale {d N : ℕ} (hN : 2 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    fluctuationScale d N (ε/2) = 2^(((d:ℝ)+1)/2)*(sqrt ((N:ℝ)*ε^(d+1)))⁻¹ := by
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  let q := ((d:ℝ)+1)/2
  have he : (ε/2)^(-q) = 2^q*(ε^q)⁻¹ := by
    rw [div_rpow hε.le (by norm_num),rpow_neg hε.le,rpow_neg (by norm_num : (0:ℝ)≤2),div_inv_eq_mul,mul_comm]
  have hs : sqrt (ε^(d+1))=ε^q := by
    rw [sqrt_eq_rpow,← rpow_natCast,← rpow_mul hε.le]; congr 1; dsimp [q]; push_cast; ring
  unfold fluctuationScale
  rw [show -((d:ℝ)+1)/2 = -q by dsimp [q]; ring,he,sqrt_mul hn.le,hs,mul_inv]
  dsimp only [q]; ring

theorem general_diagonal_bound {d N : ℕ} {χ ε : ℝ} (hd : 2 ≤ d) (hN : 2 ≤ N) (hχ : 0 ≤ χ) (hε : 0 < ε) (h₁ : ε ≤ 1) :
    diagonalBound d N χ ε ≤ 4*sourceCoefficient d χ*fluctuationScale d N (ε/2) := by
  let n : ℝ := N
  have hn₂ : 2≤n := by dsimp [n]; exact_mod_cast hN
  have hn : 0<n := by linarith
  have hns : 1 ≤ sqrt n := by exact (Real.one_le_sqrt).mpr (by linarith)
  have hsc := sourceCoefficient_nonneg hd hχ
  have he : ε^(-((d:ℝ)-1)/2) ≤ (ε/2)^(-((d:ℝ)+1)/2) := by
    apply (Real.rpow_le_rpow_of_exponent_ge hε h₁ (by linarith : -((d:ℝ)+1)/2 ≤ -((d:ℝ)-1)/2)).trans
    exact Real.rpow_le_rpow_of_nonpos (half_pos hε) (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have hn' : (n-1)⁻¹ ≤ 2*(sqrt n)⁻¹ := by
    rw [← div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ (by linarith) (sqrt_pos.2 hn)]
    nlinarith [sq_sqrt hn.le,mul_nonneg (sub_nonneg.mpr hns) (sqrt_nonneg n)]
  have hδeq : diagonalBound d N χ ε=(n-1)⁻¹*(2*sourceCoefficient d χ*ε^(-((d:ℝ)-1)/2)) := by
    unfold diagonalBound sourceCoefficient; dsimp only [n]; ring
  rw [hδeq]
  apply (mul_le_mul hn' (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*sourceCoefficient d χ))
    (by positivity) (by positivity)).trans_eq
  dsimp only [fluctuationScale,n]; ring

universe u

theorem cutoff_probability_bound {d T χ R η} (hd : 2 ≤ d) (hT : 0 < T) (hχ : 0 ≤ χ) (hR : 0 ≤ R) (hη : 0 < η) :
    ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧ ∀ {N : ℕ} {ε : ℝ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {c : Continuum d T χ R} {mode} (sys : Coupling (N := N) P c mode ε)
      (_ : 2 ≤ N) (_ : 0 < ε) (_ : ε ≤ 1), sqrt ε+diagonalBound d N χ ε ≤ a →
      P.real {ω | η ≤ trajectoryError (fun i => sys.particle i ω) (fun i => sys.reference i ω)} ≤
        C*(fluctuationScale d N (ε/2))^2 := by
  obtain ⟨θ,L,hθ,hL,hfield⟩ := good_field_stability hd hT.le hχ hR
  obtain ⟨M,hM,Hm⟩ := fluctuation_moment.{u} (p := (2:ℝ)) hd hT (by norm_num)
  let G := L*exp ((R+1)*T)
  have hG : 0 < G := by dsimp [G]; positivity
  let a := min (θ/2) (η/(4*G))
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have haθ : 2*a ≤ θ := by linarith [min_le_left (θ/2) (η/(4*G))]
  have haη : G*(2*a) < η := by
    have h := (le_div_iff₀ (show 0 < 4*G by positivity)).mp (min_le_right (θ/2) (η/(4*G)))
    change a*(4*G) ≤ η at h; linarith
  refine ⟨a,M.toReal/(a^2),ha,by positivity,?_⟩
  intro N ε Ω _ P _ c mode sys hN hε hε₁ hbias
  let h := ε/2
  have hh : 0 < h := half_pos hε
  have hh₁ : h≤1 := by dsimp [h]; linarith
  have he : 2*h=ε := by dsimp [h]; ring
  let F ω := fluctuationSize c mode ε h (fun i => sys.particle i ω) (fun i => sys.drivers.initial i ω)
  have hF : AEMeasurable F P := fluctuationSize_aemeasurable sys hd hN hT.le hχ hε h
  have hae : {ω | η ≤ trajectoryError (fun i => sys.particle i ω) (fun i => sys.reference i ω)} ≤ᵐ[P]
      {ω | (ENNReal.ofReal a)^(2:ℝ) ≤ (F ω)^(2:ℝ)} := by
    filter_upwards [initial_noise_bound sys hd hN hT.le hχ hε hh,synchronous_integral sys hd hN hT.le hχ hε,
      fluctuation_finite sys hd hN hT hχ hε hh hh₁] with ω hi heq hfin hw
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    by_contra! hsmall
    have hreal := (ENNReal.toReal_le_toReal (by exact hfin) ENNReal.ofReal_ne_top).mpr hsmall.le
    rw [ENNReal.toReal_ofReal ha.le] at hreal
    let X i := sys.particle i ω
    let Y i := sys.reference i ω
    have hf := hfield (A := 2*a) hN hh c mode X (by rw [he]; linarith) haθ (by
      intro t x
      rw [he]
      have H := ENNReal.toReal_mono hfin (hi t x)
      rw [ENNReal.toReal_ofReal (add_nonneg (abs_nonneg _) (abs_nonneg _))] at H
      exact H.trans (hreal.trans (by linarith)))
    rw [he] at hf
    have H := trajectory_good hT.le (by positivity : 0 < L*(2*a)) c mode X Y heq hf
    change η ≤ trajectoryError X Y at hw
    exact (not_le_of_gt haη) ((hw.trans H).trans_eq (by dsimp only [G]; ring))
  have ha₀ : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have hpow₀ : ENNReal.ofReal a^(2:ℝ) ≠ 0 := by positivity
  have hpowfin : ENNReal.ofReal a^(2:ℝ) ≠ ⊤ := by finiteness
  have H := (measure_mono_ae hae).trans ((meas_ge_le_lintegral_div (hF.pow_const (2:ℝ)) hpow₀ hpowfin).trans
    (mul_le_mul_left (Hm sys hN hχ hε hh hh₁) _))
  have hsc : 0 ≤ fluctuationScale d N h := by dsimp [fluctuationScale,h]; positivity
  have hr := ENNReal.toReal_mono (by finiteness) H
  simp only [ENNReal.toReal_inv,ENNReal.toReal_mul,← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal ha.le,ENNReal.toReal_ofReal hsc,Real.rpow_two] at hr
  exact hr.trans_eq (by dsimp only [h]; ring)

theorem general_cutoff_convergence {d T χ R} (hd : 2 ≤ d) (hT : 0 < T) (hχ : 0 ≤ χ)
    (ε : ℕ → ℝ) (hε : ∀ᶠ n in atTop, 0 < ε n) (hzero : Tendsto ε atTop (𝓝 0))
    (hNe : Tendsto (fun n : ℕ => (n:ℝ)*(ε n)^(d+1)) atTop atTop) {η δ : ℝ} (hη : 0<η) (hδ : 0<δ) :
    ∀ᶠ n in atTop, ∀ (mode : Convention) (c : Continuum d T χ R) (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (sys : Coupling (N := n) P c mode (ε n)),
      P.real {ω | η ≤ trajectoryError (fun i => sys.particle i ω) (fun i => sys.reference i ω)} < δ := by
  by_cases hR : 0 ≤ R
  · obtain ⟨a,C,ha,hC,H⟩ := cutoff_probability_bound.{u} hd hT hχ hR hη
    let S n := fluctuationScale d n (ε n/2)
    have hs : Tendsto S atTop (𝓝 0) := by
      have h := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hNe)).const_mul ((2:ℝ)^(((d:ℝ)+1)/2))
      apply (show Tendsto (fun n : ℕ => (2:ℝ)^(((d:ℝ)+1)/2)*(sqrt ((n:ℝ)*(ε n)^(d+1)))⁻¹) atTop (𝓝 0) by simpa using h).congr'
      filter_upwards [eventually_ge_atTop 2,hε] with n hn he
      exact (general_cutoff_scale hn he).symm
    have hmass : Tendsto (fun n => sqrt (ε n)+4*sourceCoefficient d χ*S n) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero,mul_zero,add_zero] using (hzero.sqrt.add (hs.const_mul (4*sourceCoefficient d χ)))
    have hprob : Tendsto (fun n => C*(S n)^2) atTop (𝓝 0) := by
      simpa using (hs.pow 2).const_mul C
    filter_upwards [hmass.eventually_lt_const ha,hprob.eventually_lt_const hδ,hzero.eventually_lt_const (by norm_num : (0:ℝ)<1),
      eventually_ge_atTop 2,hε] with n hb hp he₁ hn he mode c Ω _ P _ sys
    apply lt_of_le_of_lt (H sys hn he he₁.le _) hp
    exact (add_le_add le_rfl (general_diagonal_bound hd hn hχ he he₁.le)).trans hb.le
  · exact Eventually.of_forall fun _ _ c _ _ _ _ _ =>
      (hR (densityLaw_bounds c (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT.le⟩)).1).elim

end ParabolicKS
