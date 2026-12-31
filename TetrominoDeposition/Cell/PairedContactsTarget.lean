/-
Le Chen. Paired contacts from the price bound, the near-end estimate and the redraw estimate
for positions with time left in the search. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PairedContactsEndTarget

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply

universe u

/-- The part of J_p*(h) at physical launch times s = t − r > 3h^P. -/
def lateContactCount {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → Counts) (M : Ω → Bits) (t : Time) (y : ℤ) (p : ℕ) (h P : ℝ) : ℝ≥0∞ :=
  ∑' a : ℤ, weight p a * ∫⁻ s in Set.Ioc (3 * h^P) (t:ℝ),
    Competition.countAt μ N M t y a h s.toNNReal

/-- The sum of the contributions at Chapter 15. The first term includes the polynomial charge for
sites close to the cut. -/
def LateContactRecursion (α : unitInterval) : Prop :=
  ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ ω : ℝ, 0 < ω → ω < η/10 →
    ∃ P₀ : ℝ, 1 ≤ P₀ ∧ ∀ P : ℝ, P₀ ≤ P → ∀ p : ℕ, ∃ A B D c H : ℝ,
      1 ≤ A ∧ 1 ≤ B ∧ 1 ≤ D ∧ 0 < c ∧ 1 ≤ H ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α μ N M →
        ∀ t : Time, 1 ≤ (t:ℝ) → ∀ n : ℕ, 1 ≤ n → ∀ h : ℝ, H ≤ h →
          lateContactCount μ N M t n p h P ≤
            ENNReal.ofReal (A * Real.exp (A * h^(1-η))) * contactTime μ N M t n p (B*h) +
            ENNReal.ofReal A * ∑' l : ℕ, (if h ≤ D * 2^l then
              ENNReal.ofReal (Real.exp (-c * (2:ℝ)^((l:ℝ) * (1-ω)))) *
                contactCount μ N M t n p (D * 2^l) else 0)

/-- The absorption at Chapter 15, supplying the input. -/
def PairedContactsSupply : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → PricedContacts.{u} α → EndContacts.{u} α →
    LateContactRecursion.{u} α → PairedContacts.{u} α

end TetrominoDeposition.Cell
