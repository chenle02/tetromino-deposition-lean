/-
Le Chen. A small exceptional set on both sides of the median. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.CutMedianPick
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ages.Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {f : Ω → ℝ} {q t d ε : ℝ}

lemma cut_median_window (h₁ : 1/2 ≤ P.real {ω | f ω ≤ q+t})
    (h₂ : 1/2 ≤ P.real {ω | q-t < f ω})
    (hp : ∀ a : ℝ, P.real {ω | a+d < f ω} * P.real {ω | f ω ≤ a} ≤ ε) :
    P.real {ω | d+t < |f ω-q|} ≤ 4*ε := by
  have hu : P.real {ω | q+t+d < f ω} ≤ 2*ε := by
    have h := (mul_le_mul_of_nonneg_left h₁ measureReal_nonneg).trans (hp (q+t))
    linarith only [h]
  have hl : P.real {ω | f ω ≤ q-t-d} ≤ 2*ε := by
    have h := hp (q-t-d)
    rw [sub_add_cancel] at h
    have h' := (mul_le_mul_of_nonneg_right h₂ measureReal_nonneg).trans h
    linarith only [h']
  refine (measureReal_mono ?_).trans
    ((measureReal_union_le _ _).trans ((add_le_add hu hl).trans_eq (by ring)))
  intro ω hω
  change d+t < |f ω-q| at hω
  rcases lt_abs.mp hω with h | h
  · exact Or.inl (show q+t+d < f ω by linarith only [h])
  exact Or.inr (show f ω ≤ q-t-d by linarith only [h])

end TetrominoDeposition.Ages.Diagram
