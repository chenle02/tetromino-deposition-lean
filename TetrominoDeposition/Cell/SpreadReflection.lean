/-
Le Chen. Spatial differences at a fixed positive sticky fraction. Book, Chapter 14. For the
competing sources used here, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.PositiveSpread
public import TetrominoDeposition.Cell.TurnedSpread

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped Topology Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {T : Time} {u b c d r x K L J C : ℝ} {m n j : ℕ} {y : ℤ}

lemma all_spreads.{v} (α : unitInterval) (ha : 0 < α) :
    ∃ c d t₀ : ℝ, 0 < c ∧ 0 < d ∧ 2 ≤ t₀ ∧
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
      ∀ T : Time, t₀ ≤ (T:ℝ) → ∀ u : ℝ, spreadBound c d P N B T u := by
  obtain ⟨c,d,t₀,hc,hd,h0,hs⟩ := positive_spread.{v} α ha
  refine ⟨c,d,t₀,hc,hd,h0,?_⟩
  intro Ω _ P _ N B h T ht u
  rcases le_total 0 u with hu|hu
  · exact hs Ω P N B h T ht u hu
  intro n hn hn'
  obtain ⟨hL,hJ⟩ := reverse_spread h T u n
  have he := hs Ω P _ _ (reflect_inputs (shifted_inputs h n)) T ht (-u) (neg_nonneg.mpr hu) n hn
  simp only [comp_def] at he hL hJ
  rw [hL,hJ] at he
  exact he hn'

end Competition

end TetrominoDeposition.Cell
