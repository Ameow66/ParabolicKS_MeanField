module

public import ParabolicKS.SpatialNoise
public import ParabolicKS.DriftFourierIntegral

@[expose] public section
noncomputable section
open MeasureTheory Set Real

namespace ParabolicKS

def smoothedCloud {d N T} (h : ℝ) (X : Fin N → Path d T) (r : ℝ) (x : Space d) :=
  (N:ℝ)⁻¹*∑ i, heat d h (x-atTime (X i) r)

def smoothedEmpiricalFluxDiv {d N T χ R} (c : Continuum d T χ R) (mode : Convention)
    (ε u : ℝ) (X : Fin N → Path d T) (r : ℝ) (x : Space d) :=
  (N:ℝ)⁻¹*∑ i, inner ℝ (gradHeat d u (x-atTime (X i) r)) (driftAlong c mode ε X i r)

private theorem offset_difference {d : ℕ} (x y ζ : Space d) :
    -inner ℝ x ζ + inner ℝ ζ y = -(inner ℝ (x-y) ζ) := by
  rw [inner_sub_left,real_inner_comm ζ y]; ring

/-- In the spatial inversion the smooth particle term, smooth initial term and time
integral are separately frequency integrable. This identity is deterministic. -/
theorem empirical_mode_identity {d N T χ R ε} (hd : 2 ≤ d) (hN : 2 ≤ N) (hχ : 0 ≤ χ) (hε : 0 < ε)
    (c : Continuum d T χ R) (mode : Convention) (h : ℝ) (X : Fin N → Path d T) (t : Time T)
    (x ζ : Space d) :
    heatMultiplier h ζ*dampedPhase c mode ε X ζ (-inner ℝ x ζ) t =
      (N:ℝ)⁻¹*∑ i, (heatMultiplier h ζ*cos (inner ℝ (x-atTime (X i) t.val) ζ) -
        heatMultiplier (h+t.val) ζ*cos (inner ℝ (x-atTime (X i) 0) ζ) +
        ∫ r in (0:ℝ)..t.val, driftFourierTerm h t.val (atTime (X i)) (driftAlong c mode ε X i) x r ζ) := by
  let a := -inner ℝ x ζ
  let w := dampingWeight (‖ζ‖^2) t.val
  let S (i : Fin N) (r : ℝ) := sin (phaseAt a ζ (X i) r)*inner ℝ ζ (driftAlong c mode ε X i r)
  let Y i := atTime (X i)
  let b i := driftAlong c mode ε X i
  have hw : Continuous w := by change Continuous (fun r : ℝ => exp ((r-t.val)*‖ζ‖^2)); fun_prop
  have hI (i : Fin N) : IntervalIntegrable (fun r => w r*S i r) volume 0 t.val :=
    (intervalIntegrable_phaseDrift hd hN hχ hε c mode X ζ a i t).continuousOn_mul hw.continuousOn
  have hind (i : Fin N) (r : ℝ) : heatMultiplier h ζ*(w r*S i r) =
      driftFourierTerm h t.val (Y i) (b i) x r ζ := by
    change heatMultiplier h ζ*(dampingWeight (‖ζ‖^2) t.val r*
      (sin (-inner ℝ x ζ+inner ℝ ζ (Y i r))*inner ℝ ζ (b i r))) = _
    rw [offset_difference,sin_neg,real_inner_comm (b i r) ζ]
    unfold driftFourierTerm
    rw [← heatMultiplier_damping]
    ring
  have hflux : heatMultiplier h ζ*(∫ r in (0:ℝ)..t.val,w r*empiricalSineDrift c mode ε X ζ a r) =
      (N:ℝ)⁻¹*∑ i, ∫ r in (0:ℝ)..t.val, driftFourierTerm h t.val (Y i) (b i) x r ζ := by
    have he (r : ℝ) : w r*empiricalSineDrift c mode ε X ζ a r = (N:ℝ)⁻¹*∑ i, w r*S i r := by
      rw [← Finset.mul_sum]; unfold empiricalSineDrift; dsimp only [S]; ring
    simp_rw [he, ← hind,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum (fun i _ => hI i), ← Finset.mul_sum]
    ring
  have hcos (r : ℝ) : empiricalCos X ζ a r = (N:ℝ)⁻¹*∑ i, cos (inner ℝ (x-Y i r) ζ) := by
    simp only [empiricalCos,phaseAt,a,offset_difference,cos_neg,Y]
  have hzero : heatMultiplier h ζ*w 0 = heatMultiplier (h+t.val) ζ := by
    simpa [w] using heatMultiplier_damping h t.val 0 ζ
  change heatMultiplier h ζ*(empiricalCos X ζ a t.val - w 0*empiricalCos X ζ a 0 +
    (∫ r in (0:ℝ)..t.val, w r*empiricalSineDrift c mode ε X ζ a r)) = _
  rw [mul_add,mul_sub,hflux,hcos,hcos]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [← hzero]
  dsimp only [Y,b]
  ring

theorem empirical_mild_identity {d N T χ R ε h} (hd : 2 ≤ d) (hN : 2 ≤ N) (hχ : 0 ≤ χ) (hε : 0 < ε)
    (hh : 0 < h) (c : Continuum d T χ R) (mode : Convention) (X : Fin N → Path d T)
    (t : Time T) (x : Space d) :
    smoothedCloud h X t.val x = smoothedCloud (h+t.val) X 0 x -
      (∫ r in (0:ℝ)..t.val, smoothedEmpiricalFluxDiv c mode ε (h+t.val-r) X r x) +
      spatialNoise c mode ε h X t x := by
  let Y i := atTime (X i)
  let b i := driftAlong c mode ε X i
  let L (i : Fin N) (ζ : Space d) := heatMultiplier h ζ*cos (inner ℝ (x-Y i t.val) ζ)
  let J (i : Fin N) (ζ : Space d) := heatMultiplier (h+t.val) ζ*cos (inner ℝ (x-Y i 0) ζ)
  let D (i : Fin N) (ζ : Space d) := ∫ r in (0:ℝ)..t.val, driftFourierTerm h t.val (Y i) (b i) x r ζ
  have ht := t.prop.1
  have hh' : 0 < h+t.val := by linarith
  have hT := ht.trans t.prop.2
  have hY (i : Fin N) : Measurable (Y i) := measurable_atTime (X i)
  have hb (i : Fin N) : Measurable (b i) := (measurable_particleDrift c hT mode ε X i).comp
    (measurable_id.prodMk (hY i))
  have hI (i : Fin N) : IntegrableOn (b i) (Ioc 0 t.val) :=
    (integrableOn_driftAlong hd hN hT hχ hε c mode X i).mono_set (fun r hr => ⟨hr.1.le,hr.2.trans t.prop.2⟩)
  have hL (i : Fin N) : Integrable (L i) := integrable_multiplier_cos hh (by fun_prop)
  have hJ (i : Fin N) : Integrable (J i) := integrable_multiplier_cos hh' (by fun_prop)
  have hD (i : Fin N) := driftFourierTerm_inversion hh ht (hY i) (hb i) (hI i) x
  have hDint (i : Fin N) : Integrable (D i) := (hD i).1
  have hsub (i : Fin N) : Integrable (fun ζ => L i ζ-J i ζ) := (hL i).sub (hJ i)
  have hfull (i : Fin N) : Integrable (fun ζ => L i ζ-J i ζ+D i ζ) := (hsub i).add (hDint i)
  let V (i : Fin N) (r : ℝ) := inner ℝ (gradHeat d (h+t.val-r) (x-Y i r)) (b i r)
  have hV (i : Fin N) : IntervalIntegrable (V i) volume 0 t.val := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    have hprod := driftFourierTerm_product hh (hY i) (hb i) (hI i) x
    apply (hprod.integral_prod_left.const_mul (inversionConstant d)).congr
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := t.val))] with r hr
    exact (gradHeat_inversion (by linarith [hr.2] : 0 < h+t.val-r) (x-Y i r) (b i r)).symm
  have hterm (i : Fin N) : inversionConstant d*(∫ ζ, L i ζ-J i ζ+D i ζ) =
      heat d h (x-Y i t.val)-heat d (h+t.val) (x-Y i 0)+(∫ r in (0:ℝ)..t.val, V i r) := by
    rw [integral_add (hsub i) (hDint i), integral_sub (hL i) (hJ i),mul_add,mul_sub]
    exact congrArg₂ (·+·) (congrArg₂ (·-·) (heat_inversion hh _).symm (heat_inversion hh' _).symm) (hD i).2
  have hnoise : spatialNoise c mode ε h X t x = (N:ℝ)⁻¹*∑ i,
      (heat d h (x-Y i t.val)-heat d (h+t.val) (x-Y i 0)+(∫ r in (0:ℝ)..t.val, V i r)) := by
    unfold spatialNoise
    simp_rw [empirical_mode_identity hd hN hχ hε c mode h X t x]
    change inversionConstant d*(∫ ζ, (N:ℝ)⁻¹*∑ i, (L i ζ-J i ζ+D i ζ)) = _
    rw [integral_const_mul,integral_finsetSum Finset.univ (fun i _ => hfull i)]
    simp_rw [← hterm, ← Finset.mul_sum]
    ring
  change _ = _ - (∫ r in (0:ℝ)..t.val, (N:ℝ)⁻¹*∑ i, V i r)+_
  rw [hnoise,intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum (fun i _ => hV i)]
  simp only [smoothedCloud,Finset.sum_add_distrib,Finset.sum_sub_distrib,Y]
  ring

end ParabolicKS
