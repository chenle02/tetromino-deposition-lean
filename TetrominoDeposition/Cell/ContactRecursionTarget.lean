/-
Le Chen. First part. The recursion for the time near a tie, with the price weights. Book,
Chapter 15 (E:fixed-recursion, the case p = 0, the same with the weight of each price).
Statement only.
-/
module

public import TetrominoDeposition.Cell.PriceCountTarget

@[expose] public section
noncomputable section

open scoped ENNReal

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply FlatIncrements

universe u

/-- E:fixed-recursion for J_p. The exponent η is λ₀ of the book. It comes
before the loss ω of the redraw and before p, so one ω below η/4 serves every
order. The remaining constants come before the clock space, the age, the
distance and the allowance. The first term pays for a successful change of the
clocks and for the last ages, where the search has too little time left. The
sum pays for the failed tests, at their dyadic radii 2^l. -/
def ContactRecursion (α : unitInterval) : Prop :=
  ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ ω : ℝ, 0 < ω → ω < η/4 → ∀ p : ℕ,
    ∃ A D c H : ℝ, 1 ≤ A ∧ 1 ≤ D ∧ 0 < c ∧ 1 ≤ H ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
      ∀ t : Time, 1 ≤ (t:ℝ) → ∀ n : ℕ, 1 ≤ n → ∀ h : ℝ, H ≤ h →
        contactTime P N M t n p h ≤
          ENNReal.ofReal (A * scale P N M t n p * Real.exp (A * h^(1-η))) +
          ENNReal.ofReal A * ∑' l : ℕ, (if h ≤ D * 2^l then
            ENNReal.ofReal (Real.exp (-c * (2:ℝ)^((l:ℝ) * (1-ω)))) *
              contactTime P N M t n p (D * 2^l) else 0)

/-- F05. The absorption, Chapter 15. The direct count of prices gives the finiteness it needs. -/
def PricedFromRecursion : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → PriceCount.{u} → ContactRecursion.{u} α →
    PricedContacts.{u} α

end TetrominoDeposition.Cell
