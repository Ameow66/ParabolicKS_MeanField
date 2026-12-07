module

public import ParabolicKS.ContinuousDamping
public import ParabolicKS.PhysicalFrequencyIntegral

@[expose] public section
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal

namespace ParabolicKS

def empiricalCos {d N T} (X : Fin N → Path d T) (ζ : Space d) (a r : ℝ) :=
  (N:ℝ)⁻¹*∑ i, cos (phaseAt a ζ (X i) r)

def empiricalSineDrift {d N T χ R} (c : Continuum d T χ R) (mode : Convention) (ε : ℝ)
    (X : Fin N → Path d T) (ζ : Space d) (a r : ℝ) :=
  (N:ℝ)⁻¹*∑ i, sin (phaseAt a ζ (X i) r)*inner ℝ ζ (driftAlong c mode ε X i r)

def dampedPhase {d N T χ R} (c : Continuum d T χ R) (mode : Convention) (ε : ℝ)
    (X : Fin N → Path d T) (ζ : Space d) (a : ℝ) (t : Time T) :=
  empiricalCos X ζ a t.val-dampingWeight (‖ζ‖^2) t.val 0*empiricalCos X ζ a 0 +
    ∫ r in (0:ℝ)..t.val, dampingWeight (‖ζ‖^2) t.val r*empiricalSineDrift c mode ε X ζ a r

theorem continuousOn_empiricalCos {d N T} (X : Fin N → Path d T) (ζ : Space d) (a : ℝ) :
    ContinuousOn (empiricalCos X ζ a) (Icc 0 T) :=
  continuousOn_const.mul (continuousOn_finsetSum _ (fun i _ => continuous_cos.comp_continuousOn (continuousOn_phaseAt a ζ (X i))))

theorem intervalIntegrable_phaseDrift {d N T χ R ε} (hd : 2 ≤ d) (hN : 2 ≤ N) (hχ : 0 ≤ χ)
    (hε : 0 < ε) (c : Continuum d T χ R) (mode : Convention) (X : Fin N → Path d T)
    (ζ : Space d) (a : ℝ) (i : Fin N) (t : Time T) :
    IntervalIntegrable (fun r => sin (phaseAt a ζ (X i) r)*inner ℝ ζ (driftAlong c mode ε X i r))
      volume 0 t.val := by
  have hr : uIcc 0 t.val ⊆ Icc 0 T := by rw [uIcc_of_le t.prop.1]; exact Icc_subset_Icc_right t.prop.2
  have hI : IntegrableOn (fun s => inner ℝ ζ (driftAlong c mode ε X i s)) (Icc 0 T) :=
    (innerSL ℝ ζ).integrable_comp (integrableOn_driftAlong hd hN (t.prop.1.trans t.prop.2)
    hχ hε c mode X i)
  have hb : IntervalIntegrable (fun r => inner ℝ ζ (driftAlong c mode ε X i r)) volume 0 t.val := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t.prop.1]
    exact hI.mono_set (fun r hs => ⟨hs.1.le,hs.2.trans t.prop.2⟩)
  exact hb.continuousOn_mul (continuous_sin.comp_continuousOn ((continuousOn_phaseAt a ζ (X i)).mono hr))

theorem intervalIntegrable_empiricalSineDrift {d N T χ R ε} (hd : 2 ≤ d) (hN : 2 ≤ N)
    (hχ : 0 ≤ χ) (hε : 0 < ε) (c : Continuum d T χ R) (mode : Convention) (X : Fin N → Path d T)
    (ζ : Space d) (a : ℝ) (t : Time T) :
    IntervalIntegrable (empiricalSineDrift c mode ε X ζ a) volume 0 t.val := by
  change IntervalIntegrable (fun r => (N:ℝ)⁻¹*∑ i, sin (phaseAt a ζ (X i) r)*inner ℝ ζ (driftAlong c mode ε X i r)) volume 0 t.val
  simpa only [Finset.sum_apply] using
    (IntervalIntegrable.sum Finset.univ (fun i _ => intervalIntegrable_phaseDrift hd hN hχ hε
      c mode X ζ a i t)).const_mul (N:ℝ)⁻¹

theorem meanCosineResidual_eq {d N T χ R ε} (hd : 2 ≤ d) (hN : 2 ≤ N) (hχ : 0 ≤ χ)
    (hε : 0 < ε) (c : Continuum d T χ R) (mode : Convention) (X : Fin N → Path d T)
    (ζ : Space d) (a : ℝ) (t : Time T) :
    meanCosineResidual c mode ε X ζ a t = empiricalCos X ζ a t.val-empiricalCos X ζ a 0 +
      ∫ r in (0:ℝ)..t.val, empiricalSineDrift c mode ε X ζ a r + ‖ζ‖^2*empiricalCos X ζ a r := by
  have hr : uIcc 0 t.val ⊆ Icc 0 T := by rw [uIcc_of_le t.prop.1]; exact Icc_subset_Icc_right t.prop.2
  have hcos (i : Fin N) : IntervalIntegrable (fun r => cos (phaseAt a ζ (X i) r)) volume 0 t.val :=
    (continuous_cos.comp_continuousOn ((continuousOn_phaseAt a ζ (X i)).mono hr)).intervalIntegrable
  rw [intervalIntegral.integral_add (intervalIntegrable_empiricalSineDrift hd hN hχ hε c mode X ζ a t)
    (((continuousOn_empiricalCos X ζ a).mono hr).intervalIntegrable.const_mul _)]
  simp only [meanCosineResidual,cosineResidual,empiricalCos,empiricalSineDrift,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun i _ => hcos i),intervalIntegral.integral_finsetSum
      (fun i _ => intervalIntegrable_phaseDrift hd hN hχ hε c mode X ζ a i t),
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem dampedPhase_le {d N T χ R ε} (hd : 2 ≤ d) (hN : 2 ≤ N) (hχ : 0 ≤ χ)
    (hε : 0 < ε) (c : Continuum d T χ R) (mode : Convention) (X : Fin N → Path d T)
    (ζ : Space d) (a : ℝ) (t : Time T) :
    ENNReal.ofReal |dampedPhase c mode ε X ζ a t| ≤ 2*frequencyMax c mode ε X ζ a := by
  let F := empiricalCos X ζ a
  let B := empiricalSineDrift c mode ε X ζ a
  let b := ‖ζ‖^2
  let M (s : ℝ) := F s - F 0 + ∫ r in (0:ℝ)..s, B r+b*F r
  have hT := t.prop.1.trans t.prop.2
  have hM : Continuous (meanCosineResidual c mode ε X ζ a) :=
    continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_cosineResidual hd hN hT hχ hε c mode X i ζ a)
  have he (s : Time T) : M s.val = meanCosineResidual c mode ε X ζ a s := (meanCosineResidual_eq hd hN hχ hε _ _ _ _ _ _).symm
  have hMc : ContinuousOn M (Icc 0 T) := continuousOn_iff_continuous_domRestrict.mpr
    (show Continuous (fun s : Time T => M s.val) from (funext he).symm ▸ hM)
  have : Nonempty (Time T) := ⟨t⟩
  obtain ⟨tmax,_,hmax⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := Time T)) hM.abs.continuousOn
  let K := |meanCosineResidual c mode ε X ζ a tmax|
  have hK (r : ℝ) (hr : r ∈ Icc 0 t.val) : |M r| ≤ K := by
    let s : Time T := ⟨r, hr.1, hr.2.trans t.prop.2⟩
    rw [show M r = _ from he s]
    exact hmax (mem_univ s)
  have hr : uIcc 0 t.val ⊆ Icc 0 T := by rw [uIcc_of_le t.prop.1]; exact Icc_subset_Icc_right t.prop.2
  have heq := damped_residual_identity b t.val ((continuousOn_empiricalCos X ζ a).mono hr)
    (intervalIntegrable_empiricalSineDrift hd hN hχ hε c mode X ζ a t)
  change dampedPhase c mode ε X ζ a t = M t.val-∫ r in (0:ℝ)..t.val, b*dampingWeight b t.val r*M r at heq
  rw [heq]
  have h := damped_residual_le (sq_nonneg ‖ζ‖) t.prop.1 (hMc.mono (Icc_subset_Icc_right t.prop.2)) hK
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ)), ENNReal.ofReal_ofNat]
  exact mul_le_mul_right (le_iSup (fun s => ENNReal.ofReal |meanCosineResidual c mode ε X ζ a s|) tmax) _

end ParabolicKS
