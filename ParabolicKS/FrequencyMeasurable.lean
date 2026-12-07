module

public import ParabolicKS.ContinuousMaximum
import Mathlib.Topology.Order.ProjIcc

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology ENNReal

namespace ParabolicKS

attribute [local instance] pathMeas pathBorel

variable {A : Type*} [MeasurableSpace A]

private theorem measurable_of_eq_family {B : Type*} [MeasurableSpace B] {f g : A → B}
    (hf : Measurable f) (he : ∀ z, f z = g z) : Measurable g := funext he ▸ hf

theorem measurable_atTime_family {d T} (hT : 0 ≤ T) {X : A → Path d T} (hX : Measurable X)
    {t : A → ℝ} (ht : Measurable t) : Measurable (fun z => atTime (X z) (t z)) := by
  have hev : Continuous (fun q : Path d T × Time T => q.1 q.2) := continuous_eval
  have hp := (continuous_projIcc (h := hT)).measurable.comp ht
  have hm := (hev.measurable.comp (hX.prodMk hp)).indicator (ht (measurableSet_Icc (a := 0) (b := T)))
  apply measurable_of_eq_family hm
  intro z
  by_cases hz : t z ∈ Icc 0 T
  · simp [Function.comp_def,atTime,hz,Set.projIcc_of_mem hT hz]
  · simp [atTime,hz]

theorem measurable_primitive_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : A × ℝ → E} (hf : Measurable f) {t : A → ℝ} (ht : Measurable t) (hpos : ∀ z, 0 ≤ t z) :
    Measurable (fun z => ∫ r in (0:ℝ)..t z, f (z,r)) := by
  let U := {q : A × ℝ | 0 < q.2 ∧ q.2 ≤ t q.1}
  have hU : MeasurableSet U := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (ht.comp measurable_fst))
  have hm := ((hf.indicator hU).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  apply measurable_of_eq_family hm
  intro z
  rw [intervalIntegral.integral_of_le (hpos z), ← integral_indicator measurableSet_Ioc]
  rfl

theorem measurable_source_family {d T} (hT : 0 ≤ T) (χ decay ε : ℝ)
    {X : A → Path d T} (hX : Measurable X) {t : A → ℝ} (ht : Measurable t)
    {x : A → Space d} (hx : Measurable x) :
    Measurable (fun z => source χ decay ε (X z) (t z) (x z)) := by
  let lag (q : A × ℝ) := t q.1-q.2
  let v (q : A × ℝ) := x q.1-atTime (X q.1) q.2
  have hlag : Measurable lag := (ht.comp measurable_fst).sub measurable_snd
  have hv : Measurable v := (hx.comp measurable_fst).sub
    (measurable_atTime_family hT (hX.comp measurable_fst) measurable_snd)
  have hG : Measurable (fun q : A × ℝ => exp (-decay*lag q) • gradHeat d (lag q) (v q)) := by
    unfold gradHeat heat; fun_prop
  exact (measurable_primitive_family hG ((ht.sub_const ε).max measurable_const)
    (fun z => le_max_right (t z-ε) 0)).const_smul χ

theorem measurable_driftAlong_family {d N T χ R} (c : Continuum d T χ R) (hT : 0 ≤ T)
    (mode : Convention) (ε : ℝ) {X : A → Fin N → Path d T} (hX : ∀ i, Measurable (fun z => X z i))
    (i : Fin N) {t : A → ℝ} (ht : Measurable t) :
    Measurable (fun z => driftAlong c mode ε (X z) i (t z)) := by
  let x z := atTime (X z i) (t z)
  have hx : Measurable x := measurable_atTime_family hT (hX i) ht
  have hin := (measurable_initialDrift c hT).comp (ht.prodMk hx)
  have hs (j : Fin N) := measurable_source_family hT χ c.decay ε (hX j) ht hx
  cases mode with
  | inclusive => exact hin.add ((Finset.measurable_fun_sum Finset.univ (fun j _ => hs j)).const_smul (N:ℝ)⁻¹)
  | exclusive => exact hin.add ((Finset.measurable_fun_sum (Finset.univ.erase i) (fun j _ => hs j)).const_smul ((N:ℝ)-1)⁻¹)

theorem measurable_cosineResidual_family {d N T χ R} (c : Continuum d T χ R) (hT : 0 ≤ T)
    (mode : Convention) (ε : ℝ) {X : A → Fin N → Path d T} (hX : ∀ i, Measurable (fun z => X z i))
    (i : Fin N) {ζ : A → Space d} (hζ : Measurable ζ) {a : A → ℝ} (ha : Measurable a)
    {t : A → Time T} (ht : Measurable t) :
    Measurable (fun z => cosineResidual c mode ε (X z) i (ζ z) (a z) (t z)) := by
  let phase (q : A × ℝ) := phaseAt (a q.1) (ζ q.1) (X q.1 i) q.2
  have hs := measurable_atTime_family hT ((hX i).comp measurable_fst) (measurable_snd (α := A) (β := ℝ))
  have hinner : Continuous (fun q : Space d × Space d => inner ℝ q.1 q.2) := by fun_prop
  have hphase : Measurable phase := (ha.comp measurable_fst).add
    (hinner.measurable.comp ((hζ.comp measurable_fst).prodMk hs))
  have htime := measurable_subtype_coe.comp ht
  have hsrc := measurable_driftAlong_family c hT mode ε (fun j => (hX j).comp measurable_fst) i
    (measurable_snd (α := A) (β := ℝ))
  have hb := hinner.measurable.comp ((hζ.comp measurable_fst).prodMk hsrc)
  have hI := measurable_primitive_family (hphase.sin.mul hb) htime (fun z => (t z).prop.1)
  have hJ := measurable_primitive_family hphase.cos htime (fun z => (t z).prop.1)
  have hend := (hphase.comp (measurable_id.prodMk htime)).cos
  have hzero := (hphase.comp (measurable_id.prodMk (measurable_const (a := (0:ℝ))))).cos
  exact (((hend.sub hzero).add hI).add ((hζ.norm.pow_const 2).mul hJ))

/-- Measurability under simultaneous changes of paths and frequency. The supremum over all
times equals a countable dense supremum for every deterministic path ensemble. -/
theorem measurable_frequency_sup {d N T χ R ε} (hd : 2 ≤ d) (hN : 2 ≤ N) (hT : 0 ≤ T)
    (hχ : 0 ≤ χ) (hε : 0 < ε) (c : Continuum d T χ R) (mode : Convention)
    {X : A → Fin N → Path d T} (hX : ∀ i, Measurable (fun z => X z i))
    {ζ : A → Space d} (hζ : Measurable ζ) {a : A → ℝ} (ha : Measurable a) :
    Measurable (fun z => ⨆ t : Time T, ENNReal.ofReal |meanCosineResidual c mode ε (X z) (ζ z) (a z) t|) := by
  let : Nonempty (Time T) := ⟨⟨0,le_rfl,hT⟩⟩
  let ts := TopologicalSpace.denseSeq (Time T)
  let H (z : A) (t : Time T) := ENNReal.ofReal |meanCosineResidual c mode ε (X z) (ζ z) (a z) t|
  have hm (n : ℕ) : Measurable (fun z => H z (ts n)) := by
    have hs : Measurable (fun z => meanCosineResidual c mode ε (X z) (ζ z) (a z) (ts n)) :=
      measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun i _ =>
        measurable_cosineResidual_family c hT mode ε hX i hζ ha (measurable_const (a := ts n)))
    exact (continuous_abs.measurable.comp hs).ennreal_ofReal
  apply measurable_of_eq_family (Measurable.iSup hm)
  intro z
  apply le_antisymm (iSup_le (fun n => le_iSup (H z) (ts n)))
  apply iSup_le
  have hc : Continuous (H z) := ENNReal.continuous_ofReal.comp
    ((continuous_const.mul (continuous_finsetSum _ (fun i _ =>
      continuous_cosineResidual hd hN hT hχ hε c mode (X z) i (ζ z) (a z)))).abs)
  intro t
  exact (TopologicalSpace.denseRange_denseSeq (Time T)).induction_on
    (p := fun s => H z s ≤ ⨆ n, H z (ts n)) t (isClosed_le hc continuous_const)
    (fun n => le_iSup (fun j => H z (ts j)) n)

end ParabolicKS
