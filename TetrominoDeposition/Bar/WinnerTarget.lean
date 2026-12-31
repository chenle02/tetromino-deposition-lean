/-
Le Chen. The rightmost winners of the two classes for the upright bar. Statements only. The
cut of a best total is for any marks; the rest is EDGE-FIRST ONLY, as in T:sh-order. Book,
Chapter 20 (E:sh-bar-I) for the model, ("the separate rightmost optimizers", "ordinary
rightmost paths meet by N"). One-cell versions, in Exchange/PriceIdentity:
`maxCut_isGreatest`, `selPos_isGreatest_wSet1` (SelPosWSet.lean), `pval_sum_le`,
`passage_exchange_int`, `posA_le_posJ` (WinExchange.lean), `abs_sub_le_of_passage_ne_bot`,
`posA_eq_between`, `posJ_eq_between` (PosCutConst.lean), `posA_posJ_lt_at_hor`,
`posA_posJ_eq_below` (Coalescence.lean), `exists_uStar_of_meetBy` (UStar.lean).

What is not needed: the decoding of the marks from a field (FieldDecode.lean, PosBelowCong.lean),
since the marks are constant; `countsOf_fieldOf`, the part on the counts, is used unchanged.
-/
module

public import TetrominoDeposition.Bar.SampleDefs
public import TetrominoDeposition.Bar.ParentTarget
public import TetrominoDeposition.Cell.ScoreChoices

@[expose] public section
noncomputable section

open Set
open scoped NNReal Classical

namespace TetrominoDeposition.Bar

open Graphical Cell

/-- A best reward over a cut: no two parts do better, and some two parts do as well. -/
def CutTotals : Prop :=
  ∀ (n : Counts) (m : Marks), good n → ∀ s r t : Time, s ≤ r → r ≤ t →
    (∀ x y : ℤ, (∀ w, pval n m s r x w + pval n m r t w y ≤ pval n m s t x y) ∧
      ∃ w, pval n m s r x w + pval n m r t w y = pval n m s t x y) ∧
    ∀ y : ℤ, IsGreatest (range fun w : ℤ => sMax n m r w + pval n m r t w y) (sMax n m t y)

/-- A path ends within the search depth of its output. -/
def ReachBound : Prop :=
  ∀ n : Counts, good n → ∀ (s hor : Time) (w y : ℤ), passage n edgeMarks s hor w y ≠ ⊥ →
    |w - y| ≤ (scoreDepth n y (initialWindow hor) .output : ℤ)

/-- Two paths that cross may exchange their earlier parts. -/
def PassageExchange : Prop :=
  ∀ n : Counts, good n → ∀ s t : Time, s ≤ t → ∀ x y i j p q : ℤ, x < y → j ≤ i →
    passage n edgeMarks s t i x = (p : WithBot ℤ) →
    passage n edgeMarks s t j y = (q : WithBot ℤ) →
    ∃ k m : ℤ, passage n edgeMarks s t j x = (k : WithBot ℤ) ∧
      passage n edgeMarks s t i y = (m : WithBot ℤ) ∧ p + q ≤ k + m

/-- The path that prefers the right among best offers, for one output, is at each cut at the
rightmost site of all best paths to that output. -/
def SelectedWinner : Prop :=
  ∀ n : Counts, good n → ∀ r hor : Time, r ≤ hor → ∀ y : ℤ,
    IsGreatest {w : ℤ | sMax n edgeMarks r w + pval n edgeMarks r hor w y = sMax n edgeMarks hor y}
      (barSelected n (barParents n (fun _ => true) 0 hor (fun _ => 0) false fun _ => true)
        (Ioc r hor) y).2.1

/-- With the list to the left of the singleton, the two rightmost winners stay ordered, are
apart at the horizon, and once together at a cut they are together at every earlier one. -/
def WinnersOrdered : Prop :=
  ∀ n : Counts, good n → ∀ (hor : Time) (l : Ordered.Offers), (∀ k : Fin l.size, l.site k < l.j) →
    posA n edgeMarks hor l hor < posJ n edgeMarks hor l hor ∧
    (∀ s : Time, s ≤ hor → posA n edgeMarks hor l s ≤ posJ n edgeMarks hor l s) ∧
    ∀ s r : Time, s ≤ r → r ≤ hor → posA n edgeMarks hor l r = posJ n edgeMarks hor l r →
      posA n edgeMarks hor l s = posJ n edgeMarks hor l s

/-- The two rightmost winners change their sites only at finitely many ring times. -/
def WinnersPiecewise : Prop :=
  ∀ n : Counts, good n → ∀ (hor : Time) (l : Ordered.Offers),
    ∃ R : Set Time, R.Finite ∧ (∀ r ∈ R, r ≤ hor ∧ ∃ a : ℤ, ring n a r) ∧
      ∀ s t : Time, s ≤ t → t ≤ hor → (∀ r ∈ R, ¬ (s < r ∧ r ≤ t)) →
        posA n edgeMarks hor l s = posA n edgeMarks hor l t ∧
        posJ n edgeMarks hor l s = posJ n edgeMarks hor l t

/-- If the winners meet by the horizon, there is exactly one time at which they are at
neighbouring sites and together just before, and one of these two sites rings then. -/
def FirstMeeting : Prop :=
  ∀ n : Counts, good n → ∀ (hor : Time) (l : Ordered.Offers), (∀ k : Fin l.size, l.site k < l.j) →
    MeetBy n edgeMarks hor hor l →
    ∃ u : Time, 0 < u ∧ u ≤ hor ∧
      let z := posA n edgeMarks hor l u
      WinMeetPair n edgeMarks hor l z u u ∧ (ring n z u ∨ ring n (z+1) u) ∧
      ∀ (z' : ℤ) (r : Time), 0 < r → r ≤ hor → WinMeetPair n edgeMarks hor l z' r r →
        r = u ∧ z' = z

end TetrominoDeposition.Bar
