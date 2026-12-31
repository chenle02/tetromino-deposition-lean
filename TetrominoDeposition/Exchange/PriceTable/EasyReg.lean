/-
Le Chen. Pointwise Regular fields meeting_nonneg and sizes for priceFamily (61, 65).
-/
module

public import TetrominoDeposition.Exchange.PriceSampleDefs

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Classical

namespace TetrominoDeposition.Exchange.PriceTable

open Graphical

lemma meeting_nonneg_reg {Ω : Type*} [MeasurableSpace Ω] (N : Ω → Counts) (B : Ω → Cell.Bits)
    (α : ℝ) (W : ℕ → ℝ) (ζ g : ℝ) (good : Set Ω) (n : ℕ) (l : Ordered.Offers) :
    ∀ o ω, 0 ≤ ((priceFamily N B α W ζ g good).sample n l).meeting o ω := by
  intro o ω
  simp only [priceFamily]
  split
  · unfold PriceSample.meetCount
    positivity
  · exact le_rfl

lemma sizes_reg {Ω : Type*} [MeasurableSpace Ω] (N : Ω → Counts) (B : Ω → Cell.Bits)
    (α : ℝ) (W : ℕ → ℝ) (ζ g : ℝ) (good : Set Ω) (n : ℕ) (l : Ordered.Offers) :
    ∀ ω, 0 ≤ ((priceFamily N B α W ζ g good).sample n l).reach ω ∧
      0 ≤ ((priceFamily N B α W ζ g good).sample n l).steps ω := by
  intro ω
  simp only [priceFamily]
  split
  · constructor
    · apply Real.sSup_nonneg
      rintro r ⟨q, x, st, _, _, _, _, rfl⟩
      exact abs_nonneg _
    · apply Real.sSup_nonneg
      rintro r ⟨sR, tR, x, k, _, _, _, _, _, rfl⟩
      positivity
  · exact ⟨le_rfl, le_rfl⟩

end TetrominoDeposition.Exchange.PriceTable
