/-
Le Chen. Flat maximum at the duplicated endpoint. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Lift.Duplicate
public import TetrominoDeposition.Ring.ConditionalReturn.Rewards
public import TetrominoDeposition.Ring.Peak

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring.SpeedGaps

open Graphical Lift

variable {L : ℕ} [NeZero L]

lemma doubled_peak (hL : 3 ≤ L) (w : List (Letter L))
    (hw : ∀ a ∈ w, isCell a.2) (hs : Fits w) (hd : Fits (doubled w)) :
    peak (run (doubled w) 0) = peak (run w 0) := by
  have eq (x : ℤ) :
      run (doubled w) 0 (x : ZMod (2*L)) = run w 0 (x : ZMod L) := by
    have h (s : ℝ) := (Returns.wins_height hd x s).symm.trans
      ((wins_doubled hL w hw ([x],0,0) s).trans (Returns.wins_height hs x s))
    exact le_antisymm (le_of_not_gt fun a => (lt_irrefl _ ((h _).mp a)))
      (le_of_not_gt fun a => (lt_irrefl _ ((h _).mpr a)))
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hx⟩ := peak_attained (run (doubled w) 0)
    have h := eq x.val
    rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val] at h
    rw [hx, h]
    exact le_peak _ _
  · obtain ⟨x, hx⟩ := peak_attained (run w 0)
    have h := eq x.val
    rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val] at h
    rw [hx, ← h]
    exact le_peak _ _

omit [NeZero L] in
lemma doubled_length (w : List (Letter L)) : (doubled w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (_ :: _ :: doubled w).length = _
    rw [List.length_cons, List.length_cons, ih, List.length_cons]
    omega

end TetrominoDeposition.Ring.SpeedGaps
