/-
Le Chen. The three parts of the upper bound of E:power-cost that remain after the tube
argument, as statements: the typical score, the calm clocks, and the closing estimate from the
gain probabilities to the power bound. Each is proved in its own module;
`Cell/PowerRateUpper.lean` assembles them. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerRateCalm
public import TetrominoDeposition.Cell.PowerRateTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set
open scoped NNReal ENNReal

universe u

namespace TetrominoDeposition.Cell

open Graphical Competition Traced

namespace Rate

/-- The length of the short windows at the segment length k: k^(1−τ)/2000,
rounded up. -/
def shortWin (τ : ℝ) (k : ℕ) : ℕ := ⌈(k : ℝ) ^ (1 - τ) / 2000⌉₊

/-- The tolerance of the passages at the segment length k: k^(−τ)/4. -/
def tol (τ : ℝ) (k : ℕ) : ℝ := (k : ℝ) ^ (-τ) / 4

/-- U1. After a long integer time n the flat height at the origin is rarely
below v n − n^(3/5). The threshold does not depend on the clock space. -/
def TypicalScore (α : unitInterval) : Prop :=
  ∃ n₀ : ℕ, ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B → ∀ n : ℕ, n₀ ≤ n →
    P {ω | flow realStep (N ω) (marks (B ω)) 0 (initialLine 0) (n : Time) 0 <
      velocity P N (marks ∘ B) 0 * n - (n : ℝ) ^ ((3 : ℝ) / 5)} ≤ ENNReal.ofReal (1 / 8)

/-- U3. For some τ in (0, 1) the clocks over k³ segments of length k are
rarely not calm, with the depth 73 k⁴ over the horizon, the short windows
of length `shortWin τ k` with depth 73 times that, and the tolerance
`tol τ k`. The threshold does not depend on the clock space. -/
def CalmLikely (α : unitInterval) : Prop :=
  ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∃ k₀ : ℕ,
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B → ∀ k : ℕ, k₀ ≤ k →
      P {ω | ¬ Extra.Calm (N ω) (B ω) k (k ^ 3) (73 * k ^ 4) (73 * shortWin τ k) (shortWin τ k)
        (velocity P N (marks ∘ B) 0) (tol τ k)} ≤ ENNReal.ofReal (1 / 8)

/-- U2. If on some clock space the gain k^(−1+τ/2)/4 over the time k⁴ has
probability at least exp(−C k³) for all large k, then the rate has the upper
power bound. -/
def UpperOfBoost (α : unitInterval) : Prop :=
  ∀ I : ℝ → ℝ, RateBasics.{u} α I → ∀ τ C : ℝ, 0 < τ → τ < 1 → 0 < C →
    (∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B ∧
        Real.exp (-(C * (k : ℝ) ^ 3)) ≤ gainProb P N B ((k : ℝ) ^ (-1 + τ / 2) / 4) (k ^ 4)) →
    RateUpper I

end Rate

end TetrominoDeposition.Cell
