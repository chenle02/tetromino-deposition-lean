/-
Le Chen. T:line-variance (c), spatial covariance of the ancestor. Book, Chapter 13.
-/
module

public import TetrominoDeposition.EveryJar.Ancestry.Order

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set

namespace TetrominoDeposition.EveryJar.Ancestry

open Graphical

variable {n : Counts} {b : Marks}

/-- Transfer the finite-depth certificate one chain at a time, as in
`Cell.TwoProfiles.chain_shift` and `good_shift` (TwoProfiles/Search/Coins.lean).
Only the graphical clock and search definitions are needed here. -/
lemma shifted_good (hn : good n) (d : ℤ) : good (shift d n) := by
  refine ⟨regular_shift hn.1 d, fun s t hst y => ?_⟩
  have transfer (m : ℕ) (x : ℤ) (w : Set Time) :
      chain (shift d n) s m x w → chain n s m (x + d) w := by
    induction m generalizing x w with
    | zero => exact fun _ => trivial
    | succ m ih =>
      rintro ⟨u, hu, j, hj, hr, c, hc, tail⟩
      refine ⟨u, hu, j, hj, ?_, c, hc, ?_⟩
      · rw [show x + d - j = x - j + d by omega]
        exact hr
      · rw [show x + d - j + c = x - j + c + d by omega]
        exact ih _ _ tail
  obtain ⟨k, hk⟩ := hn.2 s t hst (y + d)
  exact ⟨k, fun h => hk (transfer _ _ _ h)⟩

/-- The pre-launch profile relative to the anchor is identical after the shift.
In particular the least maximizer is the same, even in a tie. -/
private lemma relative_profile (hn : good n) (b : Marks) (d a : ℤ) (u : Time) :
    shift (a - d) (jarValue (shift d n) (shiftMarks d b) false u) =
      shift a (jarValue n b false u) := by
  have hn' := shifted_good hn d
  funext c
  change jarValue (shift d n) (shiftMarks d b) false u (c + (a - d)) =
    jarValue n b false u (c + a)
  rw [show c + (a - d) = c + a - d by omega]
  exact (value_answer hn' (shiftMarks d b) false u _).unique reads_raise hn'.1
    ((value_answer hn b false u (c + a)).translate d)

private lemma translate_line (hn : good n) (d : ℤ) {y x : ℤ} {w : Set Time} {k : ℕ}
    (h : Line n b y w k x) :
    Line (shift d n) (shiftMarks d b) (y - d) w k (x - d) := by
  induction h with
  | stop no => exact .stop fun v hv hc => no v hv ((cover_shift d).mp hc)
  | @step y w u a g k x last _ ih =>
    refine .step (last.translate d) ?_
    rw [relative_profile hn b d a u, sub_add_eq_add_sub]
    exact ih

theorem translated (hn : good n) (b : Marks) (e : Bool) (t : Time) (d y : ℤ) :
    jarAncestor (shift d n) (shiftMarks d b) e t y = jarAncestor n b e t (y+d) - d := by
  have hn' := shifted_good hn d
  have h := translate_line hn d (selected_spec hn b e t (y+d)).1
  rw [add_sub_cancel_right] at h
  exact Line.unique hn'.1 (selected_spec hn' (shiftMarks d b) e t y).1 h

end TetrominoDeposition.EveryJar.Ancestry
