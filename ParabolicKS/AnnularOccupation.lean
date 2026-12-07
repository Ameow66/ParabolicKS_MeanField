module

public import ParabolicKS.IndependentCopies

@[expose] public section
noncomputable section
open Real MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology

namespace ParabolicKS

attribute [local instance] pathMeas pathBorel

def annulus (d m : ℕ) : Set (Space d) := {z | 1/((m:ℝ)+1) ≤ ‖z‖ ∧ ‖z‖ ≤ (m:ℝ)+1}

theorem measurableSet_annulus (d m : ℕ) : MeasurableSet (annulus d m) :=
  (measurableSet_le measurable_const continuous_norm.measurable).inter (measurableSet_le continuous_norm.measurable measurable_const)

theorem annulus_complement_vanishes {d : ℕ} (μ : Measure (Space d)) [IsFiniteMeasure μ] (hz : μ {0}=0) :
    ⨅ m : ℕ, μ (annulus d m)ᶜ = 0 := by
  have hmono : Monotone (annulus d) := by
    intro i j hij z hz
    have h : (i:ℝ)≤j := by exact_mod_cast hij
    exact ⟨(one_div_le_one_div_of_le (by positivity) (show (i:ℝ)+1≤j+1 by linarith)).trans hz.1,
      hz.2.trans (by linarith)⟩
  have he : (⋂ m : ℕ,(annulus d m)ᶜ) ⊆ {0} := by
    intro z h
    by_contra hn
    have hpos : 0<‖z‖ := norm_pos_iff.mpr hn
    obtain ⟨n,hn⟩ := exists_nat_gt (max (1/‖z‖) ‖z‖)
    have h₁ : 1/‖z‖ ≤ (n:ℝ)+1 := by linarith [(le_max_left (1/‖z‖) ‖z‖).trans hn.le]
    have h₂ : ‖z‖ ≤ (n:ℝ)+1 := by linarith [(le_max_right (1/‖z‖) ‖z‖).trans hn.le]
    apply (mem_iInter.mp h n)
    refine ⟨(div_le_iff₀ (by positivity)).mpr ?_,h₂⟩
    linarith [(div_le_iff₀ hpos).mp h₁]
  have hanti : Antitone (fun m => (annulus d m)ᶜ) := fun i j h => compl_subset_compl.mpr (hmono h)
  rw [← hanti.measure_iInter (fun m => (measurableSet_annulus d m).compl.nullMeasurableSet)
    ⟨0,measure_ne_top μ _⟩]
  exact le_antisymm ((measure_mono he).trans_eq hz) bot_le

/-- This Fatou estimate needs only the one-lag distributions. If the time fractions
outside each fixed annulus tend to one, their common lower limit is one, an event
of measure zero. -/
theorem outside_liminf_zero {Ω} [MeasurableSpace Ω] {P : Measure Ω}
    (F : ℕ → ℕ → Ω → ℝ≥0∞) (hf : ∀ m n, Measurable (F m n)) (p : ℕ → ℝ≥0∞)
    (hp : ⨅ m,p m=0) (hmean : ∀ m n, (∫⁻ ω,F m n ω ∂P) ≤ p m) :
    ∀ᵐ ω ∂P, (⨅ m,liminf (fun n => F m n ω) atTop) = 0 := by
  let Z ω := ⨅ m,liminf (fun n => F m n ω) atTop
  have hZ : Measurable Z := .iInf (fun m => Measurable.liminf (hf m))
  apply (lintegral_eq_zero_iff hZ).mp
  apply le_antisymm _ bot_le
  change (∫⁻ ω,Z ω ∂P) ≤ 0
  rw [← hp]
  apply le_iInf
  intro m
  apply (lintegral_mono (μ := P) (fun ω => iInf_le (fun m => liminf (fun n => F m n ω) atTop) m)).trans
  apply (lintegral_liminf_le (hf m)).trans
  exact (liminf_le_liminf (Eventually.of_forall (hmean m))).trans_eq (by simp)

def lagScale (t : ℝ) (n : ℕ) := t/((n:ℝ)+2)

theorem lagScale_properties {t : ℝ} (ht : 0<t) :
    (∀ n, 0<lagScale t n ∧ 2*lagScale t n ≤ t) ∧ Tendsto (lagScale t) atTop (𝓝 0) := by
  constructor
  · intro n
    have hx : 0<(n:ℝ)+2 := by positivity
    refine ⟨div_pos ht hx,?_⟩
    change 2*(t/((n:ℝ)+2))≤t
    rw [← mul_div_assoc,div_le_iff₀ hx]; nlinarith [mul_nonneg ht.le (Nat.cast_nonneg (α := ℝ) n)]
  · have h := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 2 (tendsto_natCast_atTop_atTop (R := ℝ)))
    change Tendsto (fun n : ℕ => t/((n:ℝ)+2)) atTop (𝓝 0)
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using h.const_mul t

def normalizedLag {d T} (Z : Path d T) (t u : ℝ) := (sqrt u)⁻¹ • (atTime Z t-atTime Z (t-u))

def outsideFraction {d T} (m n : ℕ) (Z : Path d T) (t : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (lagScale t n))⁻¹ *
    ∫⁻ u in Ioc (lagScale t n) (2*lagScale t n),
      (annulus d m)ᶜ.indicator (fun _ => (1:ℝ≥0∞)) (normalizedLag Z t u)

theorem measurable_outsideFraction {Ω d T} [MeasurableSpace Ω] (hT : 0≤T) {Z : Ω → Path d T}
    (hZ : Measurable Z) {t : Ω → ℝ} (ht : Measurable t) (m n : ℕ) :
    Measurable (fun ω => outsideFraction m n (Z ω) (t ω)) := by
  let s ω := lagScale (t ω) n
  have hs : Measurable s := ht.div_const _
  have hU : MeasurableSet {q : Ω × ℝ | q.2 ∈ Ioc (s q.1) (2*s q.1)} :=
    (measurableSet_lt (hs.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_const.mul (hs.comp measurable_fst)))
  have hz : Measurable (fun q : Ω × ℝ => normalizedLag (Z q.1) (t q.1) q.2) :=
    (measurable_snd.sqrt.inv).smul ((measurable_atTime_family hT (hZ.comp measurable_fst) (ht.comp measurable_fst)).sub
      (measurable_atTime_family hT (hZ.comp measurable_fst) ((ht.comp measurable_fst).sub measurable_snd)))
  have hj : Measurable ((annulus d m)ᶜ.indicator (fun _ => (1:ℝ≥0∞))) :=
    measurable_const.indicator (measurableSet_annulus d m).compl
  have hm := (hj.comp hz).indicator hU
  have byEq {f g : Ω → ℝ≥0∞} (hf : Measurable f) (he : ∀ z, f z=g z) : Measurable g := funext he ▸ hf
  apply byEq (hs.ennreal_ofReal.inv.mul (hm.lintegral_prod_right' (ν := volume)))
  intro ω
  unfold outsideFraction
  rw [← lintegral_indicator measurableSet_Ioc]
  rfl

theorem outsideFraction_mean {Ω d T} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hT : 0≤T) {Z : Ω → Path d T} (hZ : Measurable Z) (γ : Measure (Space d))
    {t : ℝ} (ht : 0<t)
    (hl : ∀ u ∈ Ioc 0 t, HasLaw (fun ω => normalizedLag (Z ω) t u) γ P) (m n : ℕ) :
    (∫⁻ ω,outsideFraction m n (Z ω) t ∂P) = γ (annulus d m)ᶜ := by
  let s := lagScale t n
  let U := Ioc s (2*s)
  let J := (annulus d m)ᶜ.indicator (fun _ => (1:ℝ≥0∞))
  have hs := (lagScale_properties ht).1 n
  have hU : MeasurableSet U := measurableSet_Ioc
  have hJ : Measurable J := measurable_const.indicator (measurableSet_annulus d m).compl
  have hz : Measurable (fun q : Ω × ℝ => normalizedLag (Z q.1) t q.2) :=
    measurable_snd.sqrt.inv.smul ((measurable_atTime_family hT (hZ.comp measurable_fst) measurable_const).sub
      (measurable_atTime_family hT (hZ.comp measurable_fst) (measurable_const.sub measurable_snd)))
  have hm : Measurable (fun q : Ω × ℝ => J (normalizedLag (Z q.1) t q.2)) := hJ.comp hz
  change (∫⁻ ω,(ENNReal.ofReal s)⁻¹*(∫⁻ u in U,J (normalizedLag (Z ω) t u)) ∂P)=_
  rw [lintegral_const_mul'' _ (hm.lintegral_prod_right' (ν := volume.restrict U)).aemeasurable,
    lintegral_lintegral_swap (f := fun ω u => J (normalizedLag (Z ω) t u)) hm.aemeasurable]
  have he : (∫⁻ u in U,∫⁻ ω,J (normalizedLag (Z ω) t u) ∂P) = ∫⁻ _ in U, γ (annulus d m)ᶜ := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) hU] with u hu
    rw [(hl u ⟨hs.1.trans hu.1,hu.2.trans hs.2⟩).lintegral_comp hJ.aemeasurable]
    simp [J,lintegral_indicator (measurableSet_annulus d m).compl]
  have hvol : volume U=ENNReal.ofReal s := by dsimp [U]; rw [Real.volume_Ioc]; congr 1; ring
  rw [he,setLIntegral_const,hvol,mul_left_comm,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hs.1).ne' ENNReal.ofReal_ne_top,mul_one]

theorem brownian_annular_occupation {Ω d T} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Path d T} (hZ : Measurable Z) (hT : 0≤T) (γ : Measure (Space d)) [IsFiniteMeasure γ]
    (hγ : γ {0}=0) (hl : ∀ t ∈ Ioc 0 T, ∀ u ∈ Ioc 0 t, HasLaw (fun ω => normalizedLag (Z ω) t u) γ P) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), (⨅ m,liminf (fun n => outsideFraction m n (Z ω) t) atTop)=0 := by
  have hm : Measurable (fun q : ℝ × Ω => ⨅ m,liminf (fun n => outsideFraction m n (Z q.2) q.1) atTop) :=
    .iInf (fun m => Measurable.liminf (fun n => measurable_outsideFraction hT (hZ.comp measurable_snd) measurable_fst m n))
  have H := (Measure.ae_prod_iff_ae_ae (μ := volume.restrict (Ioc 0 T)) (ν := P) (measurableSet_eq_fun hm measurable_const)).2 (by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
    exact outside_liminf_zero _ (fun m n => measurable_outsideFraction hT hZ measurable_const m n)
      _ (annulus_complement_vanishes γ hγ) (fun m n => (outsideFraction_mean hT hZ γ ht.1 (hl t ht) m n).le))
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae H)

end ParabolicKS
