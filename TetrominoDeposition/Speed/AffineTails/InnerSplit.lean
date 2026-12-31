/-
Le Chen. Unit (iii) AffineTails: splitting a `passage` witness at an intermediate
cut time via `cut_max` (exact integer weight split), and bounding the sum of
piece inner expressions by the sum of per-piece bounds (`C₂L - (h/2)|w|`). Used
for the exact-stop piece decomposition (no strips).
-/
module

public import TetrominoDeposition.Speed.AffineTails.MonoPiece
public import TetrominoDeposition.Cell.PassageSum
public import TetrominoDeposition.Speed.AffineTails.ProcMax

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open TetrominoDeposition.Graphical TetrominoDeposition.Cell

namespace TetrominoDeposition.Speed
namespace AffineTails

set_option linter.unusedSectionVars false

/-- Exact integer split of `passage` at an intermediate cut from `cut_max`. -/
lemma passage_split_int {n : Counts} {b : Marks} {a c s : Time} {x y q : ℤ}
    (hn : good n) (hac : a ≤ c) (hcs : c ≤ s)
    (hpass : passage n b a s x y = (↑q : WithBot ℤ)) :
    ∃ (z q1 q2 : ℤ), passage n b a c x z = (↑q1 : WithBot ℤ) ∧
      passage n b c s z y = (↑q2 : WithBot ℤ) ∧ q = q1 + q2 := by
  have hmax := (cut_max (n := n) (b := b) (s := a) (r := c) (t := s) (x := x) (y := y) hn hac hcs).1
  rw [hpass] at hmax
  obtain ⟨z, hz⟩ := hmax
  have hsum : passage n b a c x z + passage n b c s z y = (↑q : WithBot ℤ) := hz
  have h1ne : passage n b a c x z ≠ (⊥ : WithBot ℤ) := by
    intro hb
    rw [hb] at hsum
    simp at hsum
  have h2ne : passage n b c s z y ≠ (⊥ : WithBot ℤ) := by
    intro hb
    rw [hb] at hsum
    simp at hsum
  obtain ⟨q1, hq1⟩ := WithBot.ne_bot_iff_exists.mp h1ne
  obtain ⟨q2, hq2⟩ := WithBot.ne_bot_iff_exists.mp h2ne
  refine ⟨z, q1, q2, hq1.symm, hq2.symm, ?_⟩
  rw [← hq1, ← hq2, ← WithBot.coe_add] at hsum
  exact (WithBot.coe_inj.mp hsum.symm)

/-- Triangle inequality on inner expressions: the whole inner at `(a, s]` is at
most the sum of the two piece inners when `0 ≤ h`. -/
lemma inner_le_sum_two {u ν h g : ℝ} (hh : 0 ≤ h) {a c s : Time} {x z y q q1 q2 : ℤ}
    (hq : q = q1 + q2) :
    (q : ℝ) + u * ((x : ℝ) - y) - ((s : ℝ) - a) * g +
        h / 2 * |(x : ℝ) - y - ν * ((s : ℝ) - a)| ≤
      ((q1 : ℝ) + u * ((x : ℝ) - z) - ((c : ℝ) - a) * g +
          h / 2 * |(x : ℝ) - z - ν * ((c : ℝ) - a)|) +
      ((q2 : ℝ) + u * ((z : ℝ) - y) - ((s : ℝ) - c) * g +
          h / 2 * |(z : ℝ) - y - ν * ((s : ℝ) - c)|) := by
  subst q
  push_cast
  have hw : |(x : ℝ) - y - ν * ((s : ℝ) - a)| ≤
      |(x : ℝ) - z - ν * ((c : ℝ) - a)| + |(z : ℝ) - y - ν * ((s : ℝ) - c)| := by
    have e : (x : ℝ) - y - ν * ((s : ℝ) - a) =
        ((x : ℝ) - z - ν * ((c : ℝ) - a)) + ((z : ℝ) - y - ν * ((s : ℝ) - c)) := by ring
    rw [e]
    exact abs_add_le _ _
  nlinarith [mul_le_mul_of_nonneg_left hw (by positivity : (0 : ℝ) ≤ h / 2)]

end AffineTails
end TetrominoDeposition.Speed
