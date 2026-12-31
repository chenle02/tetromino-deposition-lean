/-
Le Chen. Turning the strict lift test into an inclusive bound on every output. Book, Chapter
17.
-/
module

public import TetrominoDeposition.Ring.ShiftLow.Target
public import TetrominoDeposition.Ring.ConditionalReturn.Rewards
public import TetrominoDeposition.Ring.ConditionalExit.Band

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Intervals

open Graphical Lift Confined

variable {L : ℕ} [NeZero L]

/-- One event on the whole profile supplies every output in the band. -/
def centred (L : ℕ) (W h : ℝ) : Set (Surface L) :=
  {H | ∀ x : ℤ, |(x:ℝ)| ≤ W → H (x : ZMod L) ≤ h}

omit [NeZero L] in
lemma centred_meas (L : ℕ) (W h : ℝ) : MeasurableSet (centred L W h) :=
  test_forall fun x => test_imp (test_const _)
    (measurableSet_le (measurable_pi_apply (x : ZMod L)) measurable_const)

lemma lowBand_iff (w : List (Letter L)) (z : ℤ) (W h : ℝ) :
    lowBand w z W h ↔ rotate (z : ZMod L) (run w 0) ∈ centred L W h := by
  constructor
  · intro hb x hx
    have hi := hb (x+z) (by simpa only [Int.cast_add,add_sub_cancel_right] using hx)
    simpa only [rotate,Int.cast_add] using hi
  · intro hb x hx
    have hi := hb (x-z) (by simpa only [Int.cast_sub] using hx)
    simpa only [rotate,Int.cast_sub,sub_add_cancel] using hi

lemma centred_iff (hL : 3 ≤ L) (n : Counts) (m : Cell.Bits) (u : Time) (W h : ℝ) :
    run (word L n m u) 0 ∈ centred L W h ↔
      ¬ onRing L u (exitStarts 0 W,0,0) h n m := by
  constructor
  · rintro hb ⟨x,p,hp,⟨hx,hv⟩,hw⟩
    have hd : |(x:ℝ)| ≤ W := by simpa using (Escape.exitStarts_iff 0 W x).mp hx
    have hh := (Returns.ring_height hL n m u x h).mp
      ⟨x,p,hp,⟨by simp,hv⟩,hw⟩
    exact hh.not_ge (hb x hd)
  · intro hw x hx
    apply le_of_not_gt
    intro hh
    obtain ⟨y,p,hp,⟨hy,hv⟩,hi⟩ := (Returns.ring_height hL n m u x h).mpr hh
    have he : y = x := List.mem_singleton.mp hy
    subst y
    exact hw ⟨x,p,hp,⟨(Escape.exitStarts_iff 0 W x).mpr (by simpa using hx),hv⟩,hi⟩

end TetrominoDeposition.Ring.Intervals
