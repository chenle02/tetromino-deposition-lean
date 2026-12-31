/-
Le Chen. Connecting the origin to a short interval of columns on the line. Book, Chapters 1
and 4.
-/
module

public import TetrominoDeposition.Cell.WindowTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Marks} {s t a : Time} {x y z i : ℤ} {g : Mark}
  {u v δ : ℝ} {side : EndFixed} {m : ℕ}

/-- Read column c to reach column j in one launch, without losing weight. -/
def offers (g : Mark) (j c : ℤ) : Prop :=
  j ∈ footprint g ∧ c ∈ readers g ∧ 0 ≤ weight g j c

theorem catalogue_moves : ∀ g : Mark, interacting g →
    offers g 0 1 ∧ (offers g 1 0 ∨ offers g 0 (-1)) := by
  unfold interacting offers
  decide

lemma move_anchor (h : interacting g) (x y : ℤ) (hne : x ≠ y) :
    ∃ i z : ℤ, offers g (z-i) (x-i) ∧ |z-y| + 1 = |x-y| := by
  obtain ⟨hl,hr⟩ := catalogue_moves _ h
  rcases lt_or_gt_of_ne hne with he|he
  · rcases hr with hw|hw
    · refine ⟨x,x+1,by simpa using hw,?_⟩
      rw [abs_of_nonpos (by omega),abs_of_nonpos (by omega)]
      omega
    · refine ⟨x+1,x+1,by simpa using hw,?_⟩
      rw [abs_of_nonpos (by omega),abs_of_nonpos (by omega)]
      omega
  · refine ⟨x-1,x-1,by simpa using hl,?_⟩
    rw [abs_of_nonneg (by omega),abs_of_nonneg (by omega)]
    omega

end TetrominoDeposition.Cell
