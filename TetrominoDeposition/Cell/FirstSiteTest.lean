/-
Le Chen. Joining prescribed sites and controlling many terminals. Book, Chapter 14. Physical
units at fixed positive fraction.
-/
module

public import TetrominoDeposition.Cell.PassageTest

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C : ℝ}

/-- Make a choice from the available sites, with an arbitrary default
when no site passes. The choice is a function only of the record. -/
lemma choose_test_site (A : ℤ → Set Catalogue) (hA : ∀ z, MeasurableSet (A z)) :
    ∃ F : Catalogue → ℤ, Measurable F ∧ ∀ r, (∃ z, r ∈ A z) → r ∈ A (F r) := by
  classical
  obtain ⟨f,hf⟩ := exists_surjective_nat ℤ
  let p (r : Catalogue) (k : ℕ) := r ∈ A (f k) ∨ ¬∃ z, r ∈ A z
  have hp (r : Catalogue) : ∃ k, p r k := by
    by_cases h : ∃ z, r ∈ A z
    · obtain ⟨z,hz⟩ := h
      obtain ⟨k,rfl⟩ := hf z
      exact ⟨k,.inl hz⟩
    exact ⟨0,.inr h⟩
  have hm : Measurable (fun r => Nat.find (hp r)) :=
    measurable_find hp fun k => (hA (f k)).union (test_exists hA).compl
  exact ⟨fun r => f (Nat.find (hp r)),(measurable_of_countable f).comp hm,
    fun r h => (Nat.find_spec (hp r)).resolve_right (not_not.mpr h)⟩

end Chord

end TetrominoDeposition.Cell
