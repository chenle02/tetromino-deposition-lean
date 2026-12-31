/-
Le Chen. Two-source contacts with little time left in the search. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.FixedCountTarget
public import TetrominoDeposition.Cell.ContactCounts

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply FlatIncrements

universe u

/-- The part of J_p*(h) with physical launch time s = t − r ≤ 3h^P.
The total age t in the scores is unchanged. -/
def endContactCount {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → Counts) (M : Ω → Bits) (t : Time) (y : ℤ) (p : ℕ) (h P : ℝ) : ℝ≥0∞ :=
  ∑' a : ℤ, weight p a * ∫⁻ s in Set.Ioc (0:ℝ) (min (t:ℝ) (3 * h^P)),
    Competition.countAt μ N M t y a h s.toNNReal

/-- Positions near the end, at the scale and ages of PairedContacts. -/
def EndContacts (α : unitInterval) : Prop :=
  ∃ lam P₀ : ℝ, 0 < lam ∧ lam < 1 ∧ 1 ≤ P₀ ∧
    ∀ P : ℝ, P₀ ≤ P → ∃ C : ℕ → ℝ,
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α μ N M →
        ∀ t : Time, 1 ≤ (t:ℝ) → ∀ n : ℕ, 1 ≤ n → ∀ (p : ℕ) (h : ℝ), 1 ≤ h →
          endContactCount μ N M t n p h P ≤
            ENNReal.ofReal (C p * scale μ N M t n p * Real.exp (C p * h ^ (1 - lam)))

/-- The near-end contribution in L:fixed-pair from L:fixed-count. -/
def EndContactsSupply : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → FixedCountBound.{u} α → EndContacts.{u} α

end TetrominoDeposition.Cell
