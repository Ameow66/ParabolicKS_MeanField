module

public import ParabolicKS.EmpiricalMeasure
public import ParabolicKS.Residual
public import ParabolicKS.AdaptedPaths
public import ParabolicKS.Dynamics
public import ParabolicKS.Statement

@[expose] public section
noncomputable section
open MeasureTheory Set Real

namespace ParabolicKS

attribute [local instance] pathMeas pathBorel

theorem physicalTrajectoryError_aemeasurable {d N T χ R ε Ω} [MeasurableSpace Ω] {P : Measure Ω}
    {c : Continuum d T χ R} {mode} (sys : Coupling (N := N) P c mode ε) :
    AEMeasurable (fun ω => trajectoryError (fun i => sys.particle i ω) (fun i => sys.reference i ω)) P := by
  have hX : AEMeasurable (fun ω i => sys.particle i ω) P := AEMeasurable.of_eval sys.particle_meas
  have hY : AEMeasurable (fun ω i => sys.reference i ω) P := AEMeasurable.of_eval sys.reference_meas
  exact hX.dist hY

theorem synchronous_integral {d N T χ R ε Ω} [MeasurableSpace Ω] {P : Measure Ω}
    {c : Continuum d T χ R} {mode} (sys : Coupling (N := N) P c mode ε)
    (hd : 2 ≤ d) (hN : 2 ≤ N) (hT : 0 ≤ T) (hχ : 0 ≤ χ) (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ i (t : Time T), sys.particle i ω t - sys.reference i ω t =
      ∫ r in (0:ℝ)..t.val, driftAlong c mode ε (fun j => sys.particle j ω) i r-c.drift r (atTime (sys.reference i ω) r) := by
  filter_upwards [synchronous_difference sys] with ω hω i t
  have hi : IntervalIntegrable (driftAlong c mode ε (fun j => sys.particle j ω) i) volume 0 t.val := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t.prop.1]
    exact (integrableOn_driftAlong hd hN hT hχ hε c mode _ i).mono_set (fun r hr => ⟨hr.1.le,hr.2.trans t.prop.2⟩)
  have hj : IntervalIntegrable (fun r => c.drift r (atTime (sys.reference i ω) r)) volume 0 t.val := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t.prop.1]
    apply (integrableOn_const measure_Ioc_lt_top.ne (C := R)).mono'
      (c.drift_meas.comp (measurable_id.prodMk (measurable_atTime _))).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with r hr
    exact (densityLaw_bounds c ⟨hr.1.le,hr.2.trans t.prop.2⟩).2.2.1 _
  rw [intervalIntegral.integral_sub hi hj]
  exact hω i t

def sourceCoefficient (d : ℕ) (χ : ℝ) :=
  χ*(4*π)^(-(d:ℝ)/2)/(((d:ℝ)-1)/2)

theorem sourceCoefficient_nonneg {d : ℕ} (hd : 2 ≤ d) {χ : ℝ} (hχ : 0 ≤ χ) : 0 ≤ sourceCoefficient d χ := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  dsimp [sourceCoefficient]; positivity [show 0<((d:ℝ)-1)/2 by linarith]

theorem trajectory_crude {d N T χ R ε} (hd : 2 ≤ d) (hN : 2 ≤ N) (hT : 0 ≤ T) (hχ : 0 ≤ χ)
    (hε : 0 < ε) (c : Continuum d T χ R) (mode : Convention) (X Y : Fin N → Path d T)
    (heq : ∀ i (t : Time T), X i t-Y i t =
      ∫ r in (0:ℝ)..t.val, driftAlong c mode ε X i r-c.drift r (atTime (Y i) r)) :
    trajectoryError X Y ≤ T*(2*R+sourceCoefficient d χ*ε^(-((d:ℝ)-1)/2)) := by
  let M := sourceCoefficient d χ*ε^(-((d:ℝ)-1)/2)
  have hR := (densityLaw_bounds c (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT⟩)).1
  have hM : 0 ≤ M := mul_nonneg (sourceCoefficient_nonneg hd hχ) (rpow_nonneg hε.le _)
  apply (trajectoryError_le_iff (mul_nonneg hT (by linarith : 0 ≤ 2*R+M))).2
  intro i t
  have hb (r : ℝ) (hr : r ∈ Ioc 0 t.val) :
      ‖driftAlong c mode ε X i r-c.drift r (atTime (Y i) r)‖ ≤ 2*R+M := by
    have hs (j : Fin N) : ‖source χ c.decay ε (X j) r (atTime (X i) r)‖ ≤ M :=
      (source_size hd hχ c.decay_nonneg hε _ _ _).trans_eq (by dsimp only [M,sourceCoefficient]; ring)
    have hi := (initialDrift_bounds c hT hr.1.le).1 (atTime (X i) r)
    have hX : ‖driftAlong c mode ε X i r‖ ≤ R+M := (norm_add_le ..).trans (add_le_add hi (norm_average_le hN mode i hs))
    have hY := (densityLaw_bounds c ⟨hr.1.le,hr.2.trans t.prop.2⟩).2.2.1 (atTime (Y i) r)
    exact (norm_sub_le ..).trans (by linarith)
  rw [heq]
  have H := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) t.prop.1 (ae_of_all _ hb)
    (intervalIntegrable_const (c := 2*R+M))
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at H
  exact H.trans (mul_le_mul_of_nonneg_right t.prop.2 (by linarith))

theorem trajectory_good {d N T χ R ε H} (hT : 0 ≤ T) (hH : 0 < H)
    (c : Continuum d T χ R) (mode : Convention) (X Y : Fin N → Path d T)
    (heq : ∀ i (t : Time T), X i t-Y i t =
      ∫ r in (0:ℝ)..t.val, driftAlong c mode ε X i r-c.drift r (atTime (Y i) r))
    (hb : ∀ i (s : Time T), ‖driftAlong c mode ε X i s.val-c.drift s.val (atTime (X i) s.val)‖ ≤ H) :
    trajectoryError X Y ≤ H*exp ((R+1)*T) := by
  have hR := (densityLaw_bounds c (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT⟩)).1
  let K := R+1
  have hK : 0<K := by dsimp [K]; linarith
  apply (trajectoryError_le_iff (by positivity)).2
  intro i t
  let bad := {s : Time T | H*exp (K*s.val) ≤ ‖X i s-Y i s‖}
  have hcl : IsClosed bad := isClosed_le (by fun_prop) (((X i).continuous.sub (Y i).continuous).norm)
  have hempty : ¬bad.Nonempty := by
    intro hnon
    obtain ⟨s,hs,hmin⟩ := hcl.isCompact.exists_isLeast hnon
    have hpt : ∀ᵐ r ∂(volume : Measure ℝ), r ∈ Ioc 0 s.val →
        ‖driftAlong c mode ε X i r-c.drift r (atTime (Y i) r)‖ ≤ (H*K)*exp (K*r) := by
      filter_upwards [(volume : Measure ℝ).ae_ne s.val] with r hrne hr
      let r' : Time T := ⟨r,hr.1.le,hr.2.trans s.prop.2⟩
      have hnot : r' ∉ bad := fun h => (not_le_of_gt (lt_of_le_of_ne hr.2 hrne)) (hmin h)
      have herr : ‖atTime (X i) r-atTime (Y i) r‖ ≤ H*exp (K*r) := by
        have H' : ‖X i r'-Y i r'‖ < H*exp (K*r) := lt_of_not_ge hnot
        have hrT : r ∈ Icc 0 T := r'.prop
        simpa only [atTime,dite_eq_left hrT] using H'.le
      have hLip := ((densityLaw_bounds c r'.prop).2.2.2 (atTime (X i) r) (atTime (Y i) r)).trans
        (mul_le_mul_of_nonneg_left herr hR)
      apply (norm_sub_le_norm_sub_add_norm_sub _ (c.drift r (atTime (X i) r)) _).trans
      apply (add_le_add (hb i r') hLip).trans
      have hE := le_mul_of_one_le_right hH.le (one_le_exp (mul_nonneg hK.le hr.1.le))
      change H+R*(H*exp (K*r)) ≤ (H*(R+1))*exp (K*r)
      linarith
    have hw : Continuous (fun r : ℝ => exp (K*r)) := by fun_prop
    have Hs := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) s.prop.1 hpt
      ((hw.intervalIntegrable _ _).const_mul (H*K))
    rw [← heq,intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left exp hK.ne',
      mul_zero,integral_exp,exp_zero,smul_eq_mul] at Hs
    have hid : H*K*(K⁻¹*(exp (K*s.val)-1))=H*(exp (K*s.val)-1) := by field_simp
    rw [hid] at Hs
    change H*exp (K*s.val) ≤ ‖X i s-Y i s‖ at hs
    linarith
  have ht : t ∉ bad := fun h => hempty ⟨t,h⟩
  exact (lt_of_not_ge ht).le.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.prop.2 hK.le)) hH.le)

end ParabolicKS
