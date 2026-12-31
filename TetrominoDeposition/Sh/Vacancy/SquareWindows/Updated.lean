/- Le Chen. X4, B5. Square windows, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Vacancy.SquareWindows.Levels

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set MeasureTheory
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy.SquareWindows
open Graphical Shells Anchor

variable {s t : Trial} {V : Windows} {L : ℝ} {a : Bool → ℝ} {h : ℝ}
  {j x y : ℤ} {β : ℝ}

abbrev up (s : Trial) (j : ℤ) := update (dataAt s) (s.o.2+j)
abbrev labelAt (s : Trial) (β : ℝ) (j x : ℤ) :=
  label (up s j) (priceAt s β) (s.o.2+x)
abbrev fullBid (s : Trial) (β : ℝ) (j x : ℤ) :=
  combined (up s j) (priceAt s β) (s.o.2+x)
def toSite (s : Trial) (β : ℝ) (j x : ℤ) :=
  if labelAt s β j x = some true then x-1 else x

lemma shift_site (s : Trial) (β : ℝ) (j x : ℤ) :
    dest (up s j) (priceAt s β) (s.o.2+x) = s.o.2 + toSite s β j x := by
  unfold dest toSite labelAt
  split <;> omega

lemma launch_index (F : Scores) (i j x : ℤ) :
    launch (i+j) F (i+x) = launch j (fun u => F (i+u)) x := by
  simp only [launch,show (i+x = i+j) = (x = j) from propext (by omega),
    show (i+x = i+j-1 ∨ i+x = i+j+1) = (x = j-1 ∨ x = j+1) from propext (by omega)]

lemma afterA (s : Trial) (β : ℝ) (j x : ℤ) :
    (up s j).A (s.o.2+x) = launch j (bid s β true) x := by
  change launch (s.o.2+j) (dataAt s).A (s.o.2+x) = _
  rw [launch_index,show bid s β true = _ from funext (bidA s β)]

lemma afterB (s : Trial) (β : ℝ) (j x : ℤ) :
    (up s j).B (s.o.2+x) + ↑(priceAt s β) = launch j (bid s β false) x := by
  change launch (s.o.2+j) (dataAt s).B (s.o.2+x) + _ = _
  rw [launch_index,show bid s β false = _ from funext (bidB s β),Pair.launch_add]

lemma Link.afterBids (d : Link s t V L a h) (hL : 1 ≤ L)
    (hj : j = 0 ∨ j = 1) (hy : y = x ∨ y = x-1) (β : ℝ) (J : Bool) :
    Above (floorBid s β L y) (floorBid t β L y)
      (launch j (bid s β J) x) (launch j (bid t β J) x) := by
  unfold launch
  split
  next ex =>
    exact d.bids hL (launched hj (m := x) (by rw [abs_le]; omega) hy) β J
  split
  next ex =>
    exact (d.waits hL hy β J).max (d.bids hL (launched hj (m := x) (by rw [abs_le]; omega) hy) β J)
  exact d.waits hL hy β J

/-- Above the floor, transporting both bids preserves ties as well as strict wins. -/
lemma Link.winner (d : Link s t V L a h) (hL : 1 ≤ L)
    (hj : j = 0 ∨ j = 1) (hy : y = x ∨ y = x-1)
    (vis : (↑(floorBid s β L y) : WithBot ℝ) ≤ fullBid s β j x) :
    Above (floorBid s β L y) (floorBid t β L y) (fullBid s β j x) (fullBid t β j x) ∧
    toSite t β j x = toSite s β j x := by
  have ha := d.afterBids hL hj hy β true
  have hb := d.afterBids hL hj hy β false
  rw [← afterA,← afterA] at ha
  rw [← afterB,← afterB] at hb
  refine ⟨ha.max hb,?_⟩
  change _ ≤ max _ _ at vis
  unfold toSite labelAt
  by_cases hs : label (up s j) (priceAt s β) (s.o.2+x) = some true
  · obtain ⟨le,_⟩ := true_iff.mp hs
    rw [max_eq_left le] at vis
    have ne := ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le
      ((ha 0 le_rfl).mp (by simpa only [add_zero] using vis)))
    rw [ite_eq_left hs,ite_eq_left (true_iff.mpr ⟨(ha.rival hb vis).2.mp le,ne⟩)]
  have hs' : label (up s j) (priceAt s β) (s.o.2+x) = some false :=
    (labelled (D := up s j) (b := priceAt s β) (i := s.o.2+x)
      (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le vis))).resolve_left hs
  have lt := false_iff.mp hs'
  rw [max_eq_right lt.le] at vis
  rw [hs',false_iff.mpr ((hb.rival ha vis).1.mp lt)]

end TetrominoDeposition.Sh.Vacancy.SquareWindows
