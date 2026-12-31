/-
Le Chen, Tetromino deposition, height fluctuations and KPZ scaling. T:single-variance
(Chapter 1), with the flat one-cell part of Chapter 2.

The use of counting paths, independence of whole site clocks and pathwise uniqueness on a common
event follows conventions seen in jsmorph/ballistic-kpz-lean, verification/StatementCheck.lean,
eccd6f8729f16c61faf1e19ca3ec20140c895e07. At α = 1 the intended comparison is on the event of all
marks true. -/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

open MeasureTheory ProbabilityTheory Function
open scoped NNReal

namespace TetrominoDeposition

variable {Ω : Type*} [MeasurableSpace Ω]

/-- N ω i t counts rings at i in (0,t]. The Poisson parameter is elapsed time. -/
def RateOne (P : Measure Ω) (N : Ω → ℤ → ℝ≥0 → ℕ) : Prop :=
  Measurable N ∧
  (∀ᵐ ω ∂P, ∀ i, N ω i 0 = 0 ∧ Monotone (N ω i) ∧ IsCadlag (N ω i)) ∧
  iIndepFun (fun i ω => N ω i) P ∧
  (∀ i, HasIndepIncrements (fun t ω => N ω i t) P) ∧
  ∀ i, ∀ s t : ℝ≥0, s ≤ t →
    HasLaw (fun ω => N ω i t - N ω i s) (poissonMeasure (t - s)) P

/-- B ω (i,k) is true for a sticky cell on arrival k+1 at site i.
The entire array is independent of the entire collection of clocks. -/
def MarkedClocks (α : unitInterval) (P : Measure Ω)
    (N : Ω → ℤ → ℝ≥0 → ℕ) (B : Ω → ℤ × ℕ → Bool) : Prop :=
  RateOne P N ∧ Measurable B ∧ IndepFun N B P ∧
  iIndepFun (fun j ω => B ω j) P ∧
  ∀ j, HasLaw (fun ω => B ω j) (bernoulliMeasure true false α) P

/-- Include realizability so that universal quantification over inputs cannot be vacuous. -/
def InputsExist.{u} (α : unitInterval) : Prop :=
  ∃ (S : Type u) (_ : MeasurableSpace S) (P : Measure S),
    IsProbabilityMeasure P ∧
    ∃ (N : S → ℤ → ℝ≥0 → ℕ) (B : S → ℤ × ℕ → Bool), MarkedClocks α P N B

/-- Unit jumps and absence of ties between sites, required in the conclusion. -/
def SimpleRings (n : ℤ → ℝ≥0 → ℕ) : Prop :=
  ∀ i, ∀ t : ℝ≥0, 0 < t → leftLim (n i) t < n i t →
    n i t = leftLim (n i) t + 1 ∧ ∀ j, j ≠ i → n j t = leftLim (n j) t

/-- Only the middle column gains a unit before the contact comparison. -/
def CellUpdate (sticky : Bool) (left here right after : ℕ) : Prop :=
  after = if sticky then max (here + 1) (max left right) else here + 1

/-- A deterministic trajectory on ℤ at nonnegative times. All three inputs at a ring
are pre-arrival heights. The count just before the ring indexes its mark. -/
def FlatPath (n : ℤ → ℝ≥0 → ℕ) (b : ℤ × ℕ → Bool) (h : ℤ → ℝ≥0 → ℕ) : Prop :=
  ∀ i, h i 0 = 0 ∧ IsCadlag (h i) ∧
    (∀ s t, s ≤ t → n i s = n i t → h i s = h i t) ∧
    ∀ t, 0 < t → leftLim (n i) t < n i t →
      CellUpdate (b (i, leftLim (n i) t))
        (leftLim (h (i - 1)) t) (leftLim (h i) t) (leftLim (h (i + 1)) t) (h i t)

/-- A measurable function of counts stopped at t and marks revealed by t.
False pads unread positions. The stopped counts identify the padding. -/
def UsesPast (N : Ω → ℤ → ℝ≥0 → ℕ) (B : Ω → ℤ × ℕ → Bool)
    (t : ℝ≥0) (X : Ω → ℕ) : Prop :=
  ∃ read : ((ℤ → ℝ≥0 → ℕ) × (ℤ × ℕ → Bool)) → ℕ, Measurable read ∧
    ∀ ω, X ω = read (fun i s => N ω i (min s t),
      fun j => if j.2 < N ω j.1 t then B ω j else false)

/-- The same full-probability event works for the entire trajectory and
for every competing deterministic path, without a measurability restriction on competitors. -/
def FlatSolution (P : Measure Ω) (N : Ω → ℤ → ℝ≥0 → ℕ) (B : Ω → ℤ × ℕ → Bool)
    (H : Ω → ℤ → ℝ≥0 → ℕ) : Prop :=
  (∀ i t, Measurable (fun ω => H ω i t) ∧ UsesPast N B t (fun ω => H ω i t)) ∧
  ∀ᵐ ω ∂P, SimpleRings (N ω) ∧ FlatPath (N ω) (B ω) (H ω) ∧
    ∀ h, FlatPath (N ω) (B ω) h → h = H ω

/-- Physical time, with the square-integrability obligation at the observed site. -/
def OriginBounds (c C γ : ℝ) (α : unitInterval) (P : Measure Ω)
    (H : Ω → ℤ → ℝ≥0 → ℕ) : Prop :=
  ∀ t : ℝ≥0,
    let X := fun ω => (H ω 0 t : ℝ)
    let scale := 1 + (α : ℝ) * (t : ℝ)
    MemLp X 2 P ∧
    c * (t : ℝ) / Real.sqrt scale ≤ variance X P ∧
    variance X P ≤ C * (t : ℝ) / scale ^ (2 * γ)

/-- T:single-variance, statement only. One triple works for all mixtures, spaces, marked clocks and
times, including α = 0, α = 1 and t = 0. -/
def SingleVariance.{u} : Prop :=
  ∃ c C γ : ℝ, 0 < c ∧ c ≤ C ∧ 0 < γ ∧
    ∀ α : unitInterval, InputsExist.{u} α ∧
      ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
        (N : S → ℤ → ℝ≥0 → ℕ) (B : S → ℤ × ℕ → Bool),
        MarkedClocks α P N B →
          ∃ H : S → ℤ → ℝ≥0 → ℕ, FlatSolution P N B H ∧ OriginBounds c C γ α P H

end TetrominoDeposition
