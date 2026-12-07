module

public import ParabolicKS.HistoryBounds
public import ParabolicKS.InitialDrift

@[expose] public section
noncomputable section
open MeasureTheory Real Set

namespace ParabolicKS

theorem norm_average_le {d N} (hN : 2 ≤ N) (mode : Convention) (i : Fin N)
    {F : Fin N → Space d} {B : ℝ} (h : ∀ j, ‖F j‖ ≤ B) : ‖average mode i F‖ ≤ B := by
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  have havg (s : Finset (Fin N)) (hs : 0 < (s.card:ℝ)) :
      ‖(s.card:ℝ)⁻¹ • ∑ j ∈ s, F j‖ ≤ B := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hs,← div_eq_inv_mul,div_le_iff₀ hs]
    calc
      _ ≤ ∑ j ∈ s, ‖F j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ s, B := Finset.sum_le_sum (fun j _ => h j)
      _ = _ := by simp [mul_comm]
  cases mode with
  | inclusive => simpa [average] using havg Finset.univ (by simpa using (show (0:ℝ)<N by linarith))
  | exclusive =>
    have hc : ((Finset.univ.erase i).card:ℝ) = (N:ℝ)-1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin,
        Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one]
    simpa only [average,hc] using havg (Finset.univ.erase i) (by rw [hc]; linarith)

theorem average_sub {d N} (mode : Convention) (i : Fin N) (F G : Fin N → Space d) :
    average mode i F-average mode i G = average mode i (fun j => F j-G j) := by
  cases mode <;> simp [average, Finset.sum_sub_distrib,smul_sub]

theorem measurable_source {d S} (χ decay ε : ℝ) (z : Path d S) :
    Measurable (Function.uncurry (source χ decay ε z)) := by
  let F (qr : (ℝ × Space d) × ℝ) := exp (-decay*(qr.1.1-qr.2)) •
    gradHeat d (qr.1.1-qr.2) (qr.1.2-atTime z qr.2)
  have hm := measurable_atTime z
  have hF : Measurable F := by dsimp [F,gradHeat,heat]; fun_prop
  let U := {qr : (ℝ × Space d) × ℝ | 0 < qr.2 ∧ qr.2 ≤ max (qr.1.1-ε) 0}
  have hU : MeasurableSet U := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (by fun_prop))
  have hi := ((hF.indicator hU).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have h (q : ℝ × Space d) : source χ decay ε z q.1 q.2 = χ • ∫ r, U.indicator F (q,r) := by
    rw [source,intervalIntegral.integral_of_le (le_max_right _ _), ← integral_indicator measurableSet_Ioc]
    rfl
  exact (show Function.uncurry (source χ decay ε z) = _ from funext h) ▸ hi.const_smul χ

theorem measurable_particleDrift {d N T χ R S} (c : Continuum d T χ R) (hT : 0 ≤ T)
    (mode : Convention) (ε : ℝ) (X : Fin N → Path d S) (i : Fin N) :
    Measurable (Function.uncurry (particleDrift c mode ε X i)) := by
  have h (j : Fin N) := measurable_source χ c.decay ε (X j)
  have hs (s : Finset (Fin N)) (k : ℝ) : Measurable (fun q : ℝ × Space d =>
      k • ∑ j ∈ s, source χ c.decay ε (X j) q.1 q.2) := by
    simpa only [Function.uncurry,Pi.smul_def'] using
      ((measurable_const (a := k)).smul (Finset.measurable_fun_sum s (fun j _ => h j)))
  cases mode with
  | inclusive => exact (measurable_initialDrift c hT).add (hs Finset.univ (N : ℝ)⁻¹)
  | exclusive => exact (measurable_initialDrift c hT).add (hs (Finset.univ.erase i) ((N : ℝ)-1)⁻¹)

/-- Fixed-cutoff Volterra bounds, valid also on a prefix of the path interval.
The history comparison at time t only uses errors at times through t. -/
theorem particleDrift_bounds {d N T χ R ε} (hd : 2 ≤ d) (hN : 2 ≤ N)
    (hT : 0 ≤ T) (hχ : 0 ≤ χ) (hε : 0 < ε) (c : Continuum d T χ R) :
    ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧ ∀ {S : ℝ} (mode : Convention) (X Y : Fin N → Path d S)
      (i : Fin N) (t : ℝ) (_ht : t ∈ Icc 0 S),
      ‖particleDrift c mode ε X i t (atTime (X i) t)‖ ≤ B ∧
      ∀ A ≥ (0:ℝ), (∀ j r, r ∈ Icc 0 t → ‖atTime (X j) r-atTime (Y j) r‖ ≤ A) →
        ‖particleDrift c mode ε X i t (atTime (X i) t) -
          particleDrift c mode ε Y i t (atTime (Y i) t)‖ ≤ L*A := by
  let H := χ*(4*π)^(-(d:ℝ)/2)*(ε^(-((d:ℝ)-1)/2)/(((d:ℝ)-1)/2))
  let K := χ*(3/2*(4*π)^(-(d:ℝ)/2))*(ε^(-(d:ℝ)/2)/((d:ℝ)/2))
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : 0 < ((d:ℝ)-1)/2 := by linarith
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hR : 0 ≤ R := (norm_nonneg _).trans ((initialDrift_bounds c hT (t := 0) le_rfl).1 0)
  refine ⟨R+H, R+2*K, by positivity, by positivity, ?_⟩
  intro S mode X Y i t ht
  have hinit := initialDrift_bounds c hT ht.1
  have hX (j : Fin N) := source_size hd hχ c.decay_nonneg hε (X j) t (atTime (X i) t)
  constructor
  · exact (norm_add_le _ _).trans (add_le_add (hinit.1 _) (norm_average_le hN mode i hX))
  · intro A hA hY
    have hxy := hY i t ⟨ht.1,le_rfl⟩
    have hs (j : Fin N) : ‖source χ c.decay ε (X j) t (atTime (X i) t) -
        source χ c.decay ε (Y j) t (atTime (Y i) t)‖ ≤ K*(A+A) := by
      refine (source_lipschitz (by omega) hχ c.decay_nonneg hε _ _ _ _ _ hA
        (fun r hr => hY j r ⟨hr.1.le,by linarith [hr.2]⟩)).trans ?_
      exact mul_le_mul_of_nonneg_left (add_le_add hxy le_rfl) hK
    unfold particleDrift
    rw [add_sub_add_comm,average_sub]
    refine (norm_add_le _ _).trans ((add_le_add ((hinit.2 _ _).trans
      (mul_le_mul_of_nonneg_left hxy hR)) (norm_average_le hN mode i hs)).trans_eq ?_)
    ring

end ParabolicKS
