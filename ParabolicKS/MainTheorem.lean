module

public import ParabolicKS.CutoffScales
public import ParabolicKS.GoodField
public import ParabolicKS.MomentComparison
public import ParabolicKS.PaperStatement

@[expose] public section
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal

namespace ParabolicKS

universe u

theorem uniform_trajectory_moments (d : ℕ) (hd : 2 ≤ d) (T χ R β : ℝ) (hT : 0 < T)
    (hχ : 0 < χ) (hβ : 0 < β) (hcut : β < 1/((d:ℝ)+1)) : MomentClaim.{u} d T χ R β := by
  intro p hp
  by_cases hR : 0 ≤ R
  · obtain ⟨θ,L,hθ,hL,hfield⟩ := good_field_stability hd hT.le hχ.le hR
    let r := rate d β
    let v := crudeExponent d β
    let m := 2+(v+r)/r
    let Q := 1+4*sourceCoefficient d χ
    let J := (2:ℝ)^(((d:ℝ)+1)/2)
    let B := T*(2*R+sourceCoefficient d χ)
    let G := L*exp ((R+1)*T)
    let K := G+B*(θ⁻¹)^m
    have hr : 0 < r := cutoff_rate_pos hβ hcut
    have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
    have hv : 0 ≤ v := by dsimp [v,crudeExponent]; positivity [show 0≤(d:ℝ)-1 by linarith]
    have hm : 1 < m := by dsimp [m]; linarith [div_nonneg (add_nonneg hv hr.le) hr.le]
    have hpow : v+r ≤ r*m := by
      dsimp only [m]; rw [mul_add,show r*((v+r)/r)=v+r by field_simp]; linarith
    have hp₀ : 0 < p := by linarith
    have hmp : 1 < m*p := lt_of_lt_of_le hm (le_mul_of_one_le_right (by linarith) hp)
    have hsrc := sourceCoefficient_nonneg hd hχ.le
    have hQ : 1 ≤ Q := by dsimp [Q]; linarith
    have hQ₀ : 0 ≤ Q := by linarith
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hG : 0 ≤ G := by dsimp [G]; positivity
    have hK : 0 ≤ K := by dsimp [K]; positivity
    obtain ⟨M,hM,hZmoment⟩ := normalised_fluctuation_moment.{u} (J := J) hd hT hmp hQ₀
    refine ⟨1+K*M.toReal^(1/p),by positivity,?_⟩
    intro N hN mode c Ω _ P _ sys
    let n : ℝ := N
    let ε := cutoff N β
    let h := ε/2
    have hn : (1:ℝ) ≤ n := by dsimp [n]; exact_mod_cast (show 1 ≤ N by omega)
    have hn₀ : 0 < n := by linarith
    obtain ⟨hε,hε₁,hs,hbias,hu⟩ := cutoff_scale_bounds hd hN hχ.le hβ hcut
    change 0<ε at hε
    change ε≤1 at hε₁
    have hh : 0<h := half_pos hε
    have hh₁ : h≤1 := by dsimp [h]; linarith
    have he : 2*h=ε := by dsimp [h]; ring
    have hnprod : n^r*n^(-r)=1 := by rw [← rpow_add hn₀]; simp
    have hnprod' : n^(-r)*n^r=1 := by rw [mul_comm,hnprod]
    have hs' : n^r*fluctuationScale d N h ≤ J := by
      change fluctuationScale d N h ≤ J*n^(-r) at hs
      calc
        _ ≤ n^r*(J*n^(-r)) := mul_le_mul_of_nonneg_left hs (rpow_nonneg hn₀.le _)
        _ = J := by rw [mul_left_comm,hnprod,mul_one]
    let X (ω : Ω) i := sys.particle i ω
    let Y (ω : Ω) i := sys.reference i ω
    let F ω := fluctuationSize c mode ε h (X ω) (fun i => sys.drivers.initial i ω)
    let Z ω := Q+n^r*(F ω).toReal
    have hF : AEMeasurable F P := fluctuationSize_aemeasurable sys hd hN hT.le hχ.le hε h
    have hZm : AEMeasurable Z P := aemeasurable_const.add (aemeasurable_const.mul hF.ennreal_toReal)
    have hZ₁ ω : 1 ≤ Z ω := hQ.trans (le_add_of_nonneg_right (by positivity))
    have hZM := hZmoment sys hN hχ.le hε hh hh₁ (rpow_nonneg hn₀.le r) hs'
    apply momentBound_of_normalised (N := N) (r := r) (Z := Z) (m := m) (by omega) (by linarith) hp₀ hK
      (physicalTrajectoryError_aemeasurable sys) hZm (fun _ => trajectoryError_nonneg _ _) (fun ω => by linarith [hZ₁ ω]) hM hZM
    filter_upwards [initial_noise_bound sys hd hN hT.le hχ.le hε hh,
      synchronous_integral sys hd hN hT.le hχ.le hε,fluctuation_finite sys hd hN hT hχ.le hε hh hh₁] with ω hfree heq hfin
    let A := n^(-r)*Z ω
    have hA : 0<A := mul_pos (rpow_pos_of_pos hn₀ _) (by linarith [hZ₁ ω])
    have hAid : A = n^(-r)*Q+(F ω).toReal := by
      dsimp only [A,Z]; rw [mul_add,← mul_assoc,hnprod',one_mul]
    have hbias' : sqrt (2*h)+diagonalBound d N χ (2*h) ≤ A := by
      rw [he,hAid]; change sqrt ε+diagonalBound d N χ ε ≤ Q*n^(-r) at hbias
      linarith [ENNReal.toReal_nonneg (a := F ω)]
    have hfree' (t : Time T) (x : Space d) :
        |smoothedCloud (h+t.val) (X ω) 0 x-evolve (h+t.val) (c.density 0) x|+
        |spatialNoise c mode (2*h) h (X ω) t x| ≤ A := by
      rw [he,hAid]
      have H := ENNReal.toReal_mono hfin (hfree t x)
      rw [ENNReal.toReal_ofReal (add_nonneg (abs_nonneg _) (abs_nonneg _))] at H
      exact H.trans (le_add_of_nonneg_left (mul_nonneg (rpow_nonneg hn₀.le _) hQ₀))
    apply exceptional_path_bound hn hm.le hpow hθ hG hB (hZ₁ ω)
    · intro hg
      have hf := hfield hN hh c mode (X ω) hbias' hg hfree'
      rw [he] at hf
      have H := trajectory_good hT.le (mul_pos hL hA) c mode (X ω) (Y ω) heq hf
      exact H.trans_eq (by dsimp only [A,G]; ring)
    · have H := trajectory_crude hd hN hT.le hχ.le hε c mode (X ω) (Y ω) heq
      rw [hu] at H
      have hnv : 1 ≤ n^v := one_le_rpow hn hv
      have hineq := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith : 0 ≤ 2*R) hnv) hT.le
      apply H.trans
      change T*(2*R+sourceCoefficient d χ*n^v) ≤ (T*(2*R+sourceCoefficient d χ))*n^v
      linarith
  · refine ⟨1,by norm_num,?_⟩
    intro N hN mode c Ω _ P _ sys
    exact (hR (densityLaw_bounds c (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT.le⟩)).1).elim

/-- Theorem 1.1, with the physical noise and equations as its public hypotheses. -/
theorem theorem11 : Theorem11Target.{u} := theorem11Target_iff_uniform_moments.mpr uniform_trajectory_moments

theorem theorem11_paper : PaperStatement.{u} := theorem11Target_iff_paper.mp theorem11

end ParabolicKS
