/-
Le Chen. The exponential rate of a gain above the speed, and a choice of gain. Statement only.
Book, Chapter 15 (E:power-rate, L:power-rate, E:power-cost).
-/
module

public import TetrominoDeposition.Cell.PowerSegmentTarget

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace TetrominoDeposition.Cell

open Graphical

universe u

namespace Rate

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The probability that the flat height at the origin after the integer time m
gains at least b per unit time above the speed. -/
def gainProb (P : Measure Ω) (N : Ω → Counts) (B : Ω → Bits) (b : ℝ) (m : ℕ) : ℝ :=
  P.real {ω | (velocity P N (marks ∘ B) 0 + b) * m ≤
    flow realStep (N ω) (marks (B ω)) 0 (initialLine 0) (m : Time) 0}

/-- The cost per unit time of that gain over m units: −(1/m) log of its
probability. -/
def cost (P : Measure Ω) (N : Ω → Counts) (B : Ω → Bits) (b : ℝ) (m : ℕ) : ℝ :=
  -(Real.log (gainProb P N B b m) / m)

/-- E:power-cost, the two power bounds of the rate on (0,1]. -/
def PowerBounds (I : ℝ → ℝ) (σ c C : ℝ) : Prop :=
  ∀ b : ℝ, 0 < b → b ≤ 1 → c * b^2 ≤ I b ∧ I b ≤ C * b^(1+σ)

/-- The choice of gain: every small y has some b in [y⁴, y] at which doubling
the gain costs at most eight times as much. Small means at most y₀ ≤ 1/2, so
that such a b is at most 1/2. -/
def Doubling (I : ℝ → ℝ) : Prop :=
  ∃ y₀ : ℝ, 0 < y₀ ∧ y₀ ≤ 1/2 ∧ ∀ y : ℝ, 0 < y → y ≤ y₀ →
    ∃ b : ℝ, y^4 ≤ b ∧ b ≤ y ∧ I (2*b) ≤ 8 * I b

end Rate

open Rate

/-- The rate I of E:power-rate at the fraction α, one real function for all
clock spaces: the first assertions of L:power-rate and the lower bound of
E:power-cost. On every clock space and for every b > 0 each gain probability
is positive, I b is the infimum of the costs over the integer times m ≥ 1 and
their limit. I vanishes at 0 and is nondecreasing and convex on [0,∞). -/
def RateBasics (α : unitInterval) (I : ℝ → ℝ) : Prop :=
  (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B → ∀ b : ℝ, 0 < b →
      (∀ m : ℕ, 1 ≤ m → 0 < gainProb P N B b m) ∧
      IsGLB ((fun m : ℕ => cost P N B b m) '' {m | 1 ≤ m}) (I b) ∧
      Tendsto (fun m : ℕ => cost P N B b m) atTop (𝓝 (I b))) ∧
  I 0 = 0 ∧ MonotoneOn I (Ici 0) ∧ ConvexOn ℝ (Ici 0) I ∧
  ∃ c : ℝ, 0 < c ∧ ∀ b : ℝ, 0 < b → b ≤ 1 → c * b^2 ≤ I b

/-- The upper bound of E:power-cost: the rate is at most a power above one
of the gain. -/
def RateUpper (I : ℝ → ℝ) : Prop :=
  ∃ σ C : ℝ, 0 < σ ∧ σ < 1 ∧ 0 < C ∧ ∀ b : ℝ, 0 < b → b ≤ 1 → I b ≤ C * b^(1+σ)

/-- L:power-rate. One rate at the fraction α, with both power bounds, σ
chosen before y, and the choice of gain for every small y. -/
def PowerRate (α : unitInterval) : Prop :=
  ∃ I : ℝ → ℝ, RateBasics.{u} α I ∧
    (∃ σ c C : ℝ, 0 < σ ∧ σ < 1 ∧ 0 < c ∧ 0 < C ∧ PowerBounds I σ c C) ∧ Doubling I

/-- The first assertions need no named input. -/
def RateBasicsSupply : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → ∃ I : ℝ → ℝ, RateBasics.{u} α I

/-- The upper bound uses the first part traced backwards. -/
def RateUpperFromSegment : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → PowerSegment.{u} α →
    ∀ I : ℝ → ℝ, RateBasics.{u} α I → RateUpper I

/-- The choice of gain is a statement about real functions. -/
def ChoiceFromBounds : Prop :=
  ∀ (I : ℝ → ℝ) (σ c C : ℝ), 0 < σ → 0 < c → 0 < C → PowerBounds I σ c C → Doubling I

end TetrominoDeposition.Cell
