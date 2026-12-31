/-
Le Chen. The experiment for the upright bar: rightmost winners, the inserted ring, the
meeting, the counted pairs and the family. Definitions only. EDGE-FIRST ONLY, as in
T:sh-order. Book, Chapter 20 (E:sh-bar-I) for the model, for the prices and the two
insertions. One-cell versions: Exchange/PriceSampleDefs.lean and `WinMeetPair`
(Exchange/PriceCoresTarget.lean). The scores, labels and prices are in Bar/PriceDefs.lean.

With edge-first contact at every ring the marks are constant. So an inserted ring changes the
clocks and not the marks, and `addBit` of the one-cell version is not needed. The clocks have
rate one and every ring is edge-first, so the family has `α = 1`. Scores and offers are in
cells: a stay earns 4 and a move 3.
-/
module

public import TetrominoDeposition.Bar.PriceDefs
public import TetrominoDeposition.Bar.HistoryTarget
public import TetrominoDeposition.Exchange.PriceSampleDefs

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal Classical

namespace TetrominoDeposition.Bar

open Graphical Cell

/-- Sites at clock time `s` on some best path of the list. -/
def winSitesA (n : Counts) (m : Marks) (hor : Time) (l : Ordered.Offers) (s : Time) : Set ℤ :=
  {w | ∃ (k : Fin l.size) (x : ℤ),
    ((l.offer k : ℝ) : WithBot ℝ) + pval n m 0 s x w + pval n m s hor w (l.site k) =
      mABot n m hor l}

/-- Sites at clock time `s` on some best path of the singleton. -/
def winSitesJ (n : Counts) (m : Marks) (hor : Time) (l : Ordered.Offers) (s : Time) : Set ℤ :=
  {w | ∃ x : ℤ, pval n m 0 s x w + pval n m s hor w l.j = mJBot n m hor l}

/-- The rightmost of these sites. -/
def posA (n : Counts) (m : Marks) (hor : Time) (l : Ordered.Offers) (s : Time) : ℤ :=
  sSup (winSitesA n m hor l s)

def posJ (n : Counts) (m : Marks) (hor : Time) (l : Ordered.Offers) (s : Time) : ℤ :=
  sSup (winSitesJ n m hor l s)

/-- At clock time `r` the two rightmost winners are at `z` and `z + 1`, and on an interval of
clock times just below `r` they are together. -/
def WinMeetPair (n : Counts) (m : Marks) (hor : Time) (l : Ordered.Offers) (z : ℤ)
    (r : Time) (rReal : ℝ) : Prop :=
  posA n m hor l r = z ∧ posJ n m hor l r = z + 1 ∧
    ∃ e : ℚ, (0 : ℝ) < (e : ℝ) ∧ ∀ q : ℚ,
      rReal - (e : ℝ) < (q : ℝ) → 0 < (q : ℝ) → (q : ℝ) < rReal →
        posA n m hor l (Real.toNNReal (q : ℝ)) = posJ n m hor l (Real.toNNReal (q : ℝ))

/-- One ring is inserted at `zIns`, at the book cut `o.1`, and the winners of the new clocks
meet there. -/
def insEvent (n : Counts) (hor : Time) (horReal : ℝ) (l : Ordered.Offers)
    (o : Exchange.Cut) (zIns : ℤ) : Prop :=
  let r : Time := (horReal - o.1).toNNReal
  WinMeetPair (Ages.Insert.addRing zIns r n) edgeMarks hor l o.2 r (horReal - o.1)

/-- `Y_o`, the number of the two insertions, at `z` and at `z + 1`, where the winners meet. -/
def meetCount (n : Counts) (hor : Time) (horReal : ℝ) (l : Ordered.Offers)
    (o : Exchange.Cut) : ℝ :=
  (if insEvent n hor horReal l o o.2 then 1 else 0) +
    (if insEvent n hor horReal l o (o.2 + 1) then 1 else 0)

/-- The two rightmost winners meet by the horizon. -/
def MeetBy (n : Counts) (m : Marks) (hor : Time) (horReal : ℝ) (l : Ordered.Offers) : Prop :=
  ∃ q : ℚ, 0 < (q : ℝ) ∧ (q : ℝ) ≤ horReal ∧
    posA n m hor l (Real.toNNReal (q : ℝ)) = posJ n m hor l (Real.toNNReal (q : ℝ))

/-- `K_*`, the largest absolute site reached from the list or the singleton. -/
def reachVal (n : Counts) (m : Marks) (hor : Time) (horReal : ℝ) (l : Ordered.Offers) : ℝ :=
  sSup {r : ℝ | ∃ (q : ℚ) (x st : ℤ), 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ horReal ∧
    (st = l.j ∨ ∃ k : Fin l.size, l.site k = st) ∧
    passage n m (Real.toNNReal (horReal - (q : ℝ))) hor x st ≠ ⊥ ∧ r = |(x : ℝ)|}

/-- `J_*`, the largest length of a chain from a site of absolute value at most `K_* + 5`. -/
def stepsVal (n : Counts) (m : Marks) (hor : Time) (horReal : ℝ) (l : Ordered.Offers) : ℝ :=
  let kr := reachVal n m hor horReal l
  sSup {r : ℝ | ∃ (sR tR : ℚ) (x : ℤ) (k : ℕ),
    0 ≤ (sR : ℝ) ∧ (sR : ℝ) ≤ (tR : ℝ) ∧ (tR : ℝ) ≤ horReal ∧
    |(x : ℝ)| ≤ kr + 5 ∧
    chain n (Real.toNNReal (sR : ℝ)) (k + 1) x
      (Ioc (Real.toNNReal (sR : ℝ)) (Real.toNNReal (tR : ℝ))) ∧
    r = ((k + 1 : ℕ) : ℝ)}

/-- The pairs `(i, x)` of the count: two histories of nearly best reward that start at the list
and at the singleton, are disjoint before a cut in `[i, i + 1)`, and are close at that cut, the
first one at `x`. -/
def countedAt (n : Counts) (hor : Time) (horReal : ℝ) (l : Ordered.Offers)
    (D : ℝ) (i x : ℤ) : Prop :=
  let ell := Real.rpow (Real.log (2 + horReal)) D
  ∃ tQ : ℚ, (i : ℝ) ≤ (tQ : ℝ) ∧ (tQ : ℝ) < (i : ℝ) + 1 ∧ 0 < (tQ : ℝ) ∧ (tQ : ℝ) < horReal ∧
    ∃ (k : Fin l.size) (p q : Shells.History) (x' : ℤ),
      let lay := Shells.before (-(horReal - (tQ : ℝ)))
      let top := Shells.before (-horReal)
      let bot := Shells.before (0 : ℝ)
      p.Across (edgeAxis n) none top bot ∧ q.Across (edgeAxis n) none top bot ∧
      l.site k = p.start ∧ q.start = l.j ∧
      p.site lay = x ∧ q.site lay = x' ∧ |(x : ℝ) - (x' : ℝ)| ≤ ell ∧
      (p.restrict top lay).Apart (q.restrict top lay) none ∧
      mAVal n edgeMarks hor l - (l.offer k + (historyReward p : ℝ)) ≤ ell ∧
      mJVal n edgeMarks hor l - (historyReward q : ℝ) ≤ ell

/-- The family of the bar on one clock space. Off `good` every quantity is zero or empty. -/
def barFamily {Ω : Type*} [MeasurableSpace Ω] (N : Ω → Counts)
    (W : ℕ → ℝ) (ζ g : ℝ) (good : Set Ω) : Exchange.Family Ω where
  α := 1
  W := W
  ζ := ζ
  g := g
  sample := fun n l =>
    let horReal : ℝ := (n : ℝ) ^ (1 + ζ)
    let hor : Time := horReal.toNNReal
    { price := fun o ω => if ω ∈ good then
        let r : Time := (horReal - o.1).toNNReal
        ∫ bp in priceSet move (N ω) edgeMarks r hor l o,
          priceInt stay move (N ω) edgeMarks r hor l o bp else 0
      capped := fun L o ω => if ω ∈ good then
        let r : Time := (horReal - o.1).toNNReal
        ∫ bp in priceSet move (N ω) edgeMarks r hor l o,
          cappedInt stay move (N ω) edgeMarks r hor l o L bp else 0
      meeting := fun o ω => if ω ∈ good then meetCount (N ω) hor horReal l o else 0
      meets := {ω | ω ∈ good ∧ MeetBy (N ω) edgeMarks hor horReal l}
      counted := fun D => {z : (ℤ × ℤ) × Ω |
        z.2 ∈ good ∧ countedAt (N z.2) hor horReal l D z.1.1 z.1.2}
      reach := fun ω => if ω ∈ good then reachVal (N ω) edgeMarks hor horReal l else 0
      steps := fun ω => if ω ∈ good then stepsVal (N ω) edgeMarks hor horReal l else 0 }

end TetrominoDeposition.Bar
