/-
Le Chen. Exterior agreement for a refreshed child in moving coordinates. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripAgreementRows
public import TetrominoDeposition.Cell.StripAgreementCuts

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Graphical

open Chord

namespace StripAgreement

/-- Compare the two records on one pair of regular, aligned films.
The time and marked launch are chosen after the pair. -/
lemma compare_pair {T a l : Time} {ν : ℝ} (W : ℕ) (i : ℤ)
    (v : SlideList) (f : Film) (p : Film × Film) :
    let S := (inStrip W i)ᶜ
    let c := -ν * ((T : ℝ) - a)
    let R := readChild a l v f
    let ready := fun g => regular (frames (refreshChild a l v f g)) ∧ aligned l v c ν g
    ready p.1 → ready (spliceRows S p) →
    sameExterior T (stripTimes T a (a+l) ν W i) (R (tape p.1))
      (R (takeRows S (tape p.1) (tape p.2))) := by
  intro S c R ready h₁ h₂
  rw [← spliceRows_tape]
  intro z t ht hout e
  refine (read_fire a l v f p.1 z t e).trans
    (Iff.trans ?_ (read_fire a l v f (spliceRows S p) z t e).symm)
  by_cases h : t ∈ Ioc a (a+l)
  · rw [in_child h₁.1 h₁.2 h, in_child h₂.1 h₂.2 h]
    exact (retained (outside_row h hout) p (t-a) e).symm
  exact off_child h₁.1 h₂.1 ht.1 h z e

end StripAgreement

end TetrominoDeposition.Cell
