module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace NNReal ENNReal

namespace ParabolicKS

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Time (T : ℝ) := Set.Icc (0 : ℝ) T
abbrev Path (d : ℕ) (T : ℝ) := C(Time T, Space d)

def heat (d : ℕ) (u : ℝ) (z : Space d) : ℝ :=
  (4 * Real.pi * u) ^ (-(d : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2) / (4 * u))

def gradHeat (d : ℕ) (u : ℝ) (z : Space d) : Space d :=
  (-(heat d u z) / (2 * u)) • z

def evolve {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (f : Space d → E) (x : Space d) : E :=
  if t = 0 then f x else ∫ y, heat d t (x - y) • f y

open scoped ContDiff in
/-- Weak partial derivative in coordinate k, tested against compactly supported smooth functions. -/
def IsWeakPartial {d : ℕ} (f g : Space d → ℝ) (k : Fin d) : Prop :=
  ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, f x * fderiv ℝ φ x (EuclideanSpace.single k 1)) = -(∫ x, g x * φ x)

def BoundedAE {d : ℕ} (f : Space d → ℝ) : Prop :=
  AEStronglyMeasurable f volume ∧ ∃ C : ℝ, ∀ᵐ x ∂volume, |f x| ≤ C

/-- W^{2,∞} given by weak derivatives; no classical second derivative is required. -/
def InitialRegularity {d : ℕ} (c : Space d → ℝ) (g : Space d → Space d) : Prop :=
  BoundedAE c ∧ ∀ k, BoundedAE (fun x => g x k) ∧ IsWeakPartial c (fun x => g x k) k ∧
    ∀ j, ∃ h : Space d → ℝ, BoundedAE h ∧ IsWeakPartial (fun x => g x k) h j

def initialDrift {d : ℕ} (χ decay : ℝ) (g : Space d → Space d) (t : ℝ) (x : Space d) :=
  (χ * Real.exp (-decay * t)) • evolve t g x

structure Continuum (d : ℕ) (T χ R : ℝ) where
  decay : ℝ
  decay_nonneg : 0 ≤ decay
  concentration : Space d → ℝ
  initialGradient : Space d → Space d
  initial_regular : InitialRegularity concentration initialGradient
  density : ℝ → Space d → ℝ
  drift : ℝ → Space d → Space d
  density_meas : Measurable (Function.uncurry density)
  drift_meas : Measurable (Function.uncurry drift)
  density_nonneg : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂volume, 0 ≤ density t x
  density_mass : ∀ t ∈ Icc 0 T, ∫⁻ x, ENNReal.ofReal (density t x) = 1
  history : ∀ t ∈ Icc 0 T, ∀ x, drift t x =
    initialDrift χ decay initialGradient t x +
    χ • ∫ r in (0 : ℝ)..t, Real.exp (-decay * (t-r)) •
      ∫ y, density r y • gradHeat d (t-r) (x-y)
  mild : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂volume, density t x =
    evolve t (density 0) x -
    ∫ s in (0 : ℝ)..t, ∫ y, density s y * inner ℝ (gradHeat d (t-s) (x-y)) (drift s y)
  /-- The three bounds in (1.9); the last one is a bound for L_b(t). -/
  regular : ∀ t ∈ Icc 0 T, ∃ a b Lb : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ Lb ∧
    a + b + Lb ≤ R ∧ (∀ᵐ x ∂volume, |density t x| ≤ a) ∧
    (∀ x, ‖drift t x‖ ≤ b) ∧ ∀ x y, ‖drift t x - drift t y‖ ≤ Lb * ‖x-y‖

inductive Convention where
  | inclusive
  | exclusive
  deriving DecidableEq

/-- Only values inside [0,T] are used by the integral equations below. -/
def atTime {d T} (z : Path d T) (s : ℝ) : Space d :=
  if hs : s ∈ Icc 0 T then z ⟨s, hs⟩ else 0

def source {d T} (χ decay ε : ℝ) (z : Path d T) (t : ℝ) (x : Space d) : Space d :=
  χ • ∫ r in (0 : ℝ)..max (t-ε) 0,
    Real.exp (-decay * (t-r)) • gradHeat d (t-r) (x - atTime z r)

def average {d N} (mode : Convention) (i : Fin N) (F : Fin N → Space d) : Space d :=
  match mode with
  | .inclusive => (N : ℝ)⁻¹ • ∑ j, F j
  | .exclusive => ((N : ℝ) - 1)⁻¹ • ∑ j ∈ Finset.univ.erase i, F j

def cutoff (N : ℕ) (β : ℝ) := (N : ℝ) ^ (-β)
def rate (d : ℕ) (β : ℝ) := min (β/2) ((1-((d : ℝ)+1)*β)/2)

def particleDrift {d N T χ R S} (c : Continuum d T χ R) (mode : Convention)
    (ε : ℝ) (X : Fin N → Path d S) (i : Fin N) (t : ℝ) (x : Space d) : Space d :=
  initialDrift χ c.decay c.initialGradient t x +
    average mode i (fun j => source χ c.decay ε (X j) t x)

structure Drivers (d N : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ρ₀ : Space d → ℝ) where
  initial : Fin N → Ω → Space d
  motion : Fin N → ℝ≥0 → Ω → Space d
  initial_law : ∀ i, HasLaw (initial i) (volume.withDensity (fun x => ENNReal.ofReal (ρ₀ x))) P
  initial_indep : iIndepFun initial P
  brownian : ∀ i k, IsBrownianReal (fun t ω => motion i t ω k) P
  noise_indep : iIndepFun (fun (ik : Fin N × Fin d) ω (t : ℝ≥0) =>
    motion ik.1 t ω ik.2) P
  initial_noise_indep : IndepFun (fun ω i => initial i ω)
    (fun ω (ik : Fin N × Fin d) (t : ℝ≥0) => motion ik.1 t ω ik.2) P

/-- Physical input to Theorem 1.1: a synchronous pair of continuous solutions.
There are no input fields for reference marginals, force errors or concentration estimates. -/
structure Coupling {d N T χ R} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (c : Continuum d T χ R) (mode : Convention) (ε : ℝ) where
  drivers : Drivers d N P (c.density 0)
  particle : Fin N → Ω → Path d T
  reference : Fin N → Ω → Path d T
  particle_meas : ∀ i, @AEMeasurable Ω (Path d T) (borel _) _ (particle i) P
  reference_meas : ∀ i, @AEMeasurable Ω (Path d T) (borel _) _ (reference i) P
  particle_eq : ∀ᵐ ω ∂P, ∀ i (t : Time T), particle i ω t =
    drivers.initial i ω + Real.sqrt 2 • drivers.motion i t.1.toNNReal ω +
    ∫ s in (0 : ℝ)..t.1,
      particleDrift c mode ε (fun j => particle j ω) i s (atTime (particle i ω) s)
  reference_eq : ∀ᵐ ω ∂P, ∀ i (t : Time T), reference i ω t =
    drivers.initial i ω + Real.sqrt 2 • drivers.motion i t.1.toNNReal ω +
    ∫ s in (0 : ℝ)..t.1, c.drift s (atTime (reference i ω) s)

end ParabolicKS
