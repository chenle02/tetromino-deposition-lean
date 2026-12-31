/- Le Chen. The price of a cut when a launch earns `σ` at its own site and offers `ρ` more than the
old score to each neighbour. The marks `m` are free too. Definitions only. Book, Chapter 20,
E:sh-bar-price-I7a (the table of `c_j` and `q_j`), used by P:sh-bar-price. The book counts in units
of four cells (stay 1, move 3/4); here the unit is one cell, so the upright bar is `σ = 4`, `ρ =
3`. These stand beside `Exchange.PriceSample` (one-cell rule), which is not changed: at `σ = 1`, `ρ
= 0` and the one-cell marks they are the same functions. The shift of the labels,
`PriceSample.shiftArr`, has no reward in it and is used as it is. -/
module

public import TetrominoDeposition.Exchange.PriceSampleDefs

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Classical

namespace TetrominoDeposition.Bar

open Graphical Cell

/-- The upright bar: catalogue shape 1. The bit is the contact, `true` for edge-first (E). -/
def barMarks (b : Bits) : Marks := fun i => (1, b i)

/-- What the bar earns when the path stays, in cells. -/
def stay : ℝ := 4

/-- What the bar earns when the path changes its site, in cells. -/
def move : ℝ := 3

/-- Best reward on clock window `(s, t]` from `x` at `s` to `y` at `t`; `⊥` if none. -/
def pval (n : Counts) (m : Marks) (s t : Time) (x y : ℤ) : WithBot ℝ :=
  Option.map (fun q : ℤ => (q : ℝ)) (passage n m s t x y)

/-- Free score of site `i` at the horizon. -/
def sMax (n : Counts) (m : Marks) (hor : Time) (i : ℤ) : WithBot ℝ :=
  sSup (Set.range (fun y : ℤ => pval n m 0 hor y i))

/-- Continuation `H(y)` on clock window `(0, r]`. -/
def hMax (n : Counts) (m : Marks) (r : Time) (y : ℤ) : WithBot ℝ :=
  sSup (Set.range (fun x : ℤ => pval n m 0 r x y))

/-- Arrivals of the list, `D^A(y)`. -/
def dA (n : Counts) (m : Marks) (r hor : Time) (l : Ordered.Offers) (y : ℤ) : WithBot ℝ :=
  Finset.univ.sup (fun k : Fin l.size =>
    ((l.offer k : ℝ) : WithBot ℝ) + pval n m r hor y (l.site k))

/-- Arrivals of the singleton, `D^j(y)`, at offer zero. -/
def dJ (n : Counts) (m : Marks) (r hor : Time) (l : Ordered.Offers) (y : ℤ) : WithBot ℝ :=
  pval n m r hor y l.j

/-- `f(y) = max(D^A(y), D^j(y) + b)` at price `bp`. -/
def fArr (n : Counts) (m : Marks) (r hor : Time) (l : Ordered.Offers) (bp : ℝ) (y : ℤ) :
    WithBot ℝ :=
  max (dA n m r hor l y) (dJ n m r hor l y + (bp : WithBot ℝ))

/-- The class of the winner at `y`: `some true` is the list, `some false` the singleton,
`none` a vacant site. Ties go to the list. -/
def labAt (n : Counts) (m : Marks) (r hor : Time) (l : Ordered.Offers) (bp : ℝ) (y : ℤ) :
    Option Bool :=
  if fArr n m r hor l bp y = ⊥ then none
  else if dA n m r hor l y < dJ n m r hor l y + (bp : WithBot ℝ) then some false else some true

/-- The update `T_l`: the launch site gains `σ`, and each neighbour is offered the old score
of the launch site plus `ρ` and keeps the better one. -/
def launchArr (σ ρ : ℝ) (lSite : ℤ) (F : ℤ → WithBot ℝ) (y : ℤ) : WithBot ℝ :=
  if y = lSite then F lSite + (σ : WithBot ℝ)
  else if y = lSite - 1 ∨ y = lSite + 1 then max (F y) (F lSite + (ρ : WithBot ℝ)) else F y

/-- The labels after `T_l`: a neighbour takes the label of the launch site exactly when it
takes its offer, that is when `F y < F lSite + ρ`. -/
def launchLab (ρ : ℝ) (lSite : ℤ) (F : ℤ → WithBot ℝ) (lab : ℤ → Option Bool) (y : ℤ) :
    Option Bool :=
  if y = lSite - 1 ∨ y = lSite + 1 then
    (if F y < F lSite + (ρ : WithBot ℝ) then lab lSite else lab y) else lab y

/-- Best totals of the two classes over the whole horizon. -/
def mABot (n : Counts) (m : Marks) (hor : Time) (l : Ordered.Offers) : WithBot ℝ :=
  Finset.univ.sup (fun k : Fin l.size =>
    ((l.offer k : ℝ) : WithBot ℝ) + sMax n m hor (l.site k))

def mJBot (n : Counts) (m : Marks) (hor : Time) (l : Ordered.Offers) : WithBot ℝ :=
  sMax n m hor l.j

def mAVal (n : Counts) (m : Marks) (hor : Time) (l : Ordered.Offers) : ℝ :=
  WithBot.unbotD 0 (mABot n m hor l)

def mJVal (n : Counts) (m : Marks) (hor : Time) (l : Ordered.Offers) : ℝ :=
  WithBot.unbotD 0 (mJBot n m hor l)

/-- `Δ = M_A - M_j`. -/
def deltaVal (n : Counts) (m : Marks) (hor : Time) (l : Ordered.Offers) : ℝ :=
  mAVal n m hor l - mJVal n m hor l

/-- The two scores at the cut `o = (_, z)`: `u` at `z` and `w` at `z + 1`. -/
def uVal (n : Counts) (m : Marks) (r hor : Time) (l : Ordered.Offers)
    (o : Exchange.Cut) (bp : ℝ) : ℝ :=
  WithBot.unbotD 0 (fArr n m r hor l bp o.2)

def wVal (n : Counts) (m : Marks) (r hor : Time) (l : Ordered.Offers)
    (o : Exchange.Cut) (bp : ℝ) : ℝ :=
  WithBot.unbotD 0 (fArr n m r hor l bp (o.2 + 1))

/-- First row of the table, launch at `z`: the missing site `z + 1{u + ρ > w}`. -/
def czVal (ρ : ℝ) (n : Counts) (m : Marks) (r hor : Time) (l : Ordered.Offers)
    (o : Exchange.Cut) (bp : ℝ) : ℤ :=
  if uVal n m r hor l o bp + ρ > wVal n m r hor l o bp then o.2 + 1 else o.2

/-- Second row of the table, launch at `z + 1`: the missing site `z - 1{w + ρ > u}`. -/
def cz1Val (ρ : ℝ) (n : Counts) (m : Marks) (r hor : Time) (l : Ordered.Offers)
    (o : Exchange.Cut) (bp : ℝ) : ℤ :=
  if wVal n m r hor l o bp + ρ > uVal n m r hor l o bp then o.2 - 1 else o.2

/-- `G_l`, the best total when the launch at `lSite` comes first and the shift second. -/
def gVal (σ ρ : ℝ) (n : Counts) (m : Marks) (r hor : Time) (l : Ordered.Offers) (bp : ℝ)
    (lSite : ℤ) : ℝ :=
  WithBot.unbotD 0 (sSup (Set.range (fun y : ℤ =>
    Exchange.PriceSample.shiftArr (launchArr σ ρ lSite (fArr n m r hor l bp))
      (launchLab ρ lSite (fArr n m r hor l bp) (labAt n m r hor l bp)) y + hMax n m r y)))

/-- The prices with strict winners, the list at `z` and the singleton at `z + 1`, without the
two ties of the table, `u + ρ = w` and `w + ρ = u`. -/
def priceSet (ρ : ℝ) (n : Counts) (m : Marks) (r hor : Time) (l : Ordered.Offers)
    (o : Exchange.Cut) : Set ℝ :=
  {bp : ℝ | dJ n m r hor l o.2 + (bp : WithBot ℝ) < dA n m r hor l o.2 ∧
        dA n m r hor l (o.2 + 1) < dJ n m r hor l (o.2 + 1) + (bp : WithBot ℝ) ∧
        uVal n m r hor l o bp + ρ ≠ wVal n m r hor l o bp ∧
        wVal n m r hor l o bp + ρ ≠ uVal n m r hor l o bp}

/-- The integrand of `X_o`: the sum over the two launches of `(q_j + H(c_j) - G_j)_+`, with
`q_z = min(u + ρ, w)` and `q_{z+1} = min(u, w + ρ)`. -/
def priceInt (σ ρ : ℝ) (n : Counts) (m : Marks) (r hor : Time) (l : Ordered.Offers)
    (o : Exchange.Cut) (bp : ℝ) : ℝ :=
  let u := uVal n m r hor l o bp
  let w := wVal n m r hor l o bp
  let hA := WithBot.unbotD 0 (hMax n m r (czVal ρ n m r hor l o bp))
  let hB := WithBot.unbotD 0 (hMax n m r (cz1Val ρ n m r hor l o bp))
  let gA := gVal σ ρ n m r hor l bp o.2
  let gB := gVal σ ρ n m r hor l bp (o.2 + 1)
  max (min (u + ρ) w + hA - gA) 0 + max (min u (w + ρ) + hB - gB) 0

/-- The truncated integrand, with the three cuts at level `L` of the one-cell version. -/
def cappedInt (σ ρ : ℝ) (n : Counts) (m : Marks) (r hor : Time) (l : Ordered.Offers)
    (o : Exchange.Cut) (L : ℝ) (bp : ℝ) : ℝ :=
  if |bp - deltaVal n m hor l| ≤ L then
    let u := uVal n m r hor l o bp
    let w := wVal n m r hor l o bp
    let hA := WithBot.unbotD 0 (hMax n m r (czVal ρ n m r hor l o bp))
    let hB := WithBot.unbotD 0 (hMax n m r (cz1Val ρ n m r hor l o bp))
    let gA := max (gVal σ ρ n m r hor l bp o.2)
      (max (mAVal n m hor l) (mJVal n m hor l + bp) - L)
    let gB := max (gVal σ ρ n m r hor l bp (o.2 + 1))
      (max (mAVal n m hor l) (mJVal n m hor l + bp) - L)
    min L (max (min (u + ρ) w + hA - gA) 0) + min L (max (min u (w + ρ) + hB - gB) 0)
  else 0

/-- The size of the scores at the cut, plus the move reward. -/
def priceSpan (ρ : ℝ) (n : Counts) (m : Marks) (r hor : Time) (l : Ordered.Offers)
    (o : Exchange.Cut) : ℝ :=
  |WithBot.unbotD 0 (dA n m r hor l o.2)| + |WithBot.unbotD 0 (dJ n m r hor l (o.2+1))| +
    |WithBot.unbotD 0 (hMax n m r (o.2-1))| + |WithBot.unbotD 0 (hMax n m r o.2)| +
    |WithBot.unbotD 0 (hMax n m r (o.2+1))| + ρ

end TetrominoDeposition.Bar
