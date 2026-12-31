/-
Le Chen. Sites and paths for the extension. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.ExtensionGridBounds

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace ExtensionGrid

variable {S L η X : ℝ}

lemma prescribed_range {k : ℝ} (ht : 1 ≤ X)
    (hs : tp X 499 ≤ S) (hs' : S ≤ tp X 502) (hk : 1 ≤ k) (hk' : k ≤ tp X 3) :
    X^((44:ℝ)/100) ≤ k*S ∧ k*S ≤ X^((51:ℝ)/100) ∧
    0 ≤ S ∧ S ≤ X^((51:ℝ)/100) ∧ S ≤ X^((5:ℝ)/1000)*(k*S) := by
  have hp := (tp_pos ht 499).trans_le hs
  have hl := le_mul_of_one_le_left hp.le hk
  have hu := mul_le_mul hk' hs' hp.le (tp_pos ht 3).le
  rw [tp_mul ht] at hu
  have h₁ : X^((44:ℝ)/100) ≤ tp X 499 :=
    Real.rpow_le_rpow_of_exponent_le ht (by norm_num : (44:ℝ)/100 ≤ 499/1000)
  have h₂ : tp X (3+502) ≤ X^((51:ℝ)/100) :=
    Real.rpow_le_rpow_of_exponent_le ht (by norm_num : (3+502:ℝ)/1000 ≤ 51/100)
  refine ⟨h₁.trans (hs.trans hl),hu.trans h₂,hp.le,hl.trans (hu.trans h₂),?_⟩
  exact hl.trans (le_mul_of_one_le_left (hp.le.trans hl)
    (Real.one_le_rpow ht (by norm_num)))

lemma short_time (ht : 1 ≤ X) (hd : tp X 890 ≤ η*X) (h₁ : η ≤ 1)
    (hl : L = η*X) : X^((89:ℝ)/100) ≤ L ∧ L ≤ 3*X ∧ 1 ≤ L := by
  rw [hl]
  have hx := mul_le_of_le_one_left (zero_le_one.trans ht) h₁
  exact ⟨by rw [show (89:ℝ)/100 = 890/1000 by norm_num]; exact hd,
    by linarith only [ht,hx],(one_le_tp ht (by norm_num : (0:ℝ) ≤ 890)).trans hd⟩

end ExtensionGrid

end TetrominoDeposition.Cell
