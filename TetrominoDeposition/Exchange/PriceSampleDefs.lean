/-
Le Chen. The physical cut weights and counts on one clock space (definitions only). Book,
Chapter 16. Book time t at horizon hor is clock time r = hor - t: list sites sit at clock time
hor and continuations run on clock window (0, r]. Fields use one shared clock event `good`:
outside `good` all real fields are 0 and `meets`, `counted` are empty. Definitions only.
-/
module

public import TetrominoDeposition.Exchange.TimesTarget
public import TetrominoDeposition.Cell.FlatTarget
public import TetrominoDeposition.Ages.InsertRing
public import TetrominoDeposition.Shells.Cost

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Classical

namespace TetrominoDeposition.Exchange

open Graphical Cell

namespace PriceSample

/-- Passage reward on clock window `(s, t]` with first spatial site at `s` and second at `t`,
as a real or vacant value in `WithBot ℝ`. -/
def pval (n : Counts) (b : Bits) (s t : Time) (x y : ℤ) : WithBot ℝ :=
  Option.map (fun q : ℤ => (q : ℝ)) (passage n (marks b) s t x y)

/-- Free score `S_N(i) = max_y passage 0 hor y i`. -/
def sMax (n : Counts) (b : Bits) (hor : Time) (i : ℤ) : WithBot ℝ :=
  sSup (Set.range (fun y : ℤ => pval n b 0 hor y i))

/-- Continuation `H(y) = max_x passage 0 r x y` (clock window `(0, r]`). -/
def hMax (n : Counts) (b : Bits) (r : Time) (y : ℤ) : WithBot ℝ :=
  sSup (Set.range (fun x : ℤ => pval n b 0 r x y))

/-- List arrivals `D^A(y) = max_k (offer_k + passage r hor y site_k)`. -/
def dA (n : Counts) (b : Bits) (r hor : Time) (l : Ordered.Offers) (y : ℤ) : WithBot ℝ :=
  Finset.univ.sup (fun k : Fin l.size =>
    ((l.offer k : ℝ) : WithBot ℝ) + pval n b r hor y (l.site k))

/-- Singleton arrivals `D^j(y)` (original offer zero). -/
def dJ (n : Counts) (b : Bits) (r hor : Time) (l : Ordered.Offers) (y : ℤ) : WithBot ℝ :=
  pval n b r hor y l.j

/-- `F(y) = max(D^A(y), D^j(y) + b)`. -/
def fArr (n : Counts) (b : Bits) (r hor : Time) (l : Ordered.Offers) (bp : ℝ) (y : ℤ) : WithBot ℝ :=
  max (dA n b r hor l y) (dJ n b r hor l y + (bp : WithBot ℝ))

/-- Deterministic label: `some true` is `A`, `some false` is `j`, `none` vacant.
Ties go to `A`; `priceSet` excludes ties at the two cut sites. -/
def labAt (n : Counts) (b : Bits) (r hor : Time) (l : Ordered.Offers) (bp : ℝ) (y : ℤ) :
    Option Bool :=
  if fArr n b r hor l bp y = ⊥ then none
  else if dA n b r hor l y < dJ n b r hor l y + (bp : WithBot ℝ) then some false else some true

/-- Left shift by one of entries labelled `A`, vacant sites `⊥`. -/
def shiftArr (F : ℤ → WithBot ℝ) (lab : ℤ → Option Bool) (x : ℤ) : WithBot ℝ :=
  max (if lab x = some true then ⊥ else F x)
      (if lab (x + 1) = some true then F (x + 1) else ⊥)

/-- `T_l` on arrival scores: add one at `lSite`, offer old value there to both
neighbours, receiver keeps the better score. -/
def launchArr (lSite : ℤ) (F : ℤ → WithBot ℝ) (y : ℤ) : WithBot ℝ :=
  if y = lSite then F lSite + 1
  else if y = lSite - 1 ∨ y = lSite + 1 then max (F y) (F lSite) else F y

/-- Labels after `T_l` (label of the winning offer): at neighbours `l±1` the
label becomes `lab lSite` when `F y < F lSite`, otherwise `lab y`; other sites keep `lab y`. -/
def launchLab (lSite : ℤ) (F : ℤ → WithBot ℝ) (lab : ℤ → Option Bool) (y : ℤ) : Option Bool :=
  if y = lSite - 1 ∨ y = lSite + 1 then (if F y < F lSite then lab lSite else lab y) else lab y

/-- Full-horizon class maxima as `WithBot ℝ` values. -/
def mABot (n : Counts) (b : Bits) (hor : Time) (l : Ordered.Offers) : WithBot ℝ :=
  Finset.univ.sup (fun k : Fin l.size =>
    ((l.offer k : ℝ) : WithBot ℝ) + sMax n b hor (l.site k))

def mJBot (n : Counts) (b : Bits) (hor : Time) (l : Ordered.Offers) : WithBot ℝ :=
  sMax n b hor l.j

def mAVal (n : Counts) (b : Bits) (hor : Time) (l : Ordered.Offers) : ℝ :=
  WithBot.unbotD 0 (mABot n b hor l)

def mJVal (n : Counts) (b : Bits) (hor : Time) (l : Ordered.Offers) : ℝ :=
  WithBot.unbotD 0 (mJBot n b hor l)

/-- `Δ = M_A - M_j`. -/
def deltaVal (n : Counts) (b : Bits) (hor : Time) (l : Ordered.Offers) : ℝ :=
  mAVal n b hor l - mJVal n b hor l

def uVal (n : Counts) (b : Bits) (r hor : Time) (l : Ordered.Offers) (o : Cut) (bp : ℝ) : ℝ :=
  WithBot.unbotD 0 (fArr n b r hor l bp o.2)

def wVal (n : Counts) (b : Bits) (r hor : Time) (l : Ordered.Offers) (o : Cut) (bp : ℝ) : ℝ :=
  WithBot.unbotD 0 (fArr n b r hor l bp (o.2 + 1))

/-- Missing sites `(c_z, c_{z+1})` of E:tt-missing. -/
def czVal (n : Counts) (b : Bits) (r hor : Time) (l : Ordered.Offers) (o : Cut) (bp : ℝ) : ℤ :=
  if uVal n b r hor l o bp > wVal n b r hor l o bp then o.2 + 1 else o.2

def cz1Val (n : Counts) (b : Bits) (r hor : Time) (l : Ordered.Offers) (o : Cut) (bp : ℝ) : ℤ :=
  if uVal n b r hor l o bp > wVal n b r hor l o bp then o.2 else o.2 - 1

/-- `G_l` at launch site `lSite` and clock cut time `r`. -/
def gVal (n : Counts) (b : Bits) (r hor : Time) (l : Ordered.Offers) (bp : ℝ) (lSite : ℤ) : ℝ :=
  WithBot.unbotD 0 (sSup (Set.range (fun y : ℤ =>
    shiftArr (launchArr lSite (fArr n b r hor l bp))
      (launchLab lSite (fArr n b r hor l bp) (labAt n b r hor l bp)) y + hMax n b r y)))

/-- The set `I_o` of prices with strict labels `A` at `z` and `j` at `z+1`,
also avoiding `u_* = w_*` (a single price). -/
def priceSet (n : Counts) (b : Bits) (r hor : Time) (l : Ordered.Offers) (o : Cut) : Set ℝ :=
  {bp : ℝ | dJ n b r hor l o.2 + (bp : WithBot ℝ) < dA n b r hor l o.2 ∧
        dA n b r hor l (o.2 + 1) < dJ n b r hor l (o.2 + 1) + (bp : WithBot ℝ) ∧
        uVal n b r hor l o bp ≠ wVal n b r hor l o bp}

/-- Untruncated `b`-integrand of `X_o` (E:tt-X). -/
def priceInt (n : Counts) (b : Bits) (r hor : Time) (l : Ordered.Offers) (o : Cut) (bp : ℝ) : ℝ :=
  let u := uVal n b r hor l o bp
  let w := wVal n b r hor l o bp
  let hA := WithBot.unbotD 0 (hMax n b r (czVal n b r hor l o bp))
  let hB := WithBot.unbotD 0 (hMax n b r (cz1Val n b r hor l o bp))
  let gA := gVal n b r hor l bp o.2
  let gB := gVal n b r hor l bp (o.2 + 1)
  max (min u w + hA - gA) 0 + max (min u w + hB - gB) 0

/-- Truncated `b`-integrand `X_o^L`: the same `I_o` and integrand base, with the three cuts
inside the integral. -/
def cappedInt (n : Counts) (b : Bits) (r hor : Time) (l : Ordered.Offers) (o : Cut)
    (L : ℝ) (bp : ℝ) : ℝ :=
  if |bp - deltaVal n b hor l| ≤ L then
    let u := uVal n b r hor l o bp
    let w := wVal n b r hor l o bp
    let hA := WithBot.unbotD 0 (hMax n b r (czVal n b r hor l o bp))
    let hB := WithBot.unbotD 0 (hMax n b r (cz1Val n b r hor l o bp))
    let gA := max (gVal n b r hor l bp o.2) (max (mAVal n b hor l) (mJVal n b hor l + bp) - L)
    let gB := max (gVal n b r hor l bp (o.2 + 1)) (max (mAVal n b hor l) (mJVal n b hor l + bp) - L)
    min L (max (min u w + hA - gA) 0) + min L (max (min u w + hB - gB) 0)
  else 0

/-- Sites `w` at clock time `s` on some full-horizon `A`-winner path. -/
def winSitesA (n : Counts) (b : Bits) (hor : Time) (l : Ordered.Offers) (s : Time) : Set ℤ :=
  {w | ∃ (k : Fin l.size) (x : ℤ),
    ((l.offer k : ℝ) : WithBot ℝ) + pval n b 0 s x w + pval n b s hor w (l.site k) = mABot n b hor l}

/-- Sites at clock time `s` on some full-horizon singleton winner path. -/
def winSitesJ (n : Counts) (b : Bits) (hor : Time) (l : Ordered.Offers) (s : Time) : Set ℤ :=
  {w | ∃ x : ℤ, pval n b 0 s x w + pval n b s hor w l.j = mJBot n b hor l}

/-- Rightmost winning site at clock time `s`. -/
def posA (n : Counts) (b : Bits) (hor : Time) (l : Ordered.Offers) (s : Time) : ℤ :=
  sSup (winSitesA n b hor l s)

def posJ (n : Counts) (b : Bits) (hor : Time) (l : Ordered.Offers) (s : Time) : ℤ :=
  sSup (winSitesJ n b hor l s)

/-- Insertion experiment at site `zIns` and book cut `o.1` (clock time `r = hor - o.1`):
one E (`true`) inserted into `(Counts, Bits)` via `addRing`/`addBit`. Both positions
are taken in the inserted system `(n', b')`: at clock `r` (just before insertion, window
`(r, hor]` excluding the inserted launch) winners at `(z, z+1)`, and at all rational clock
times in some interval `(r - e, r)` together just after. -/
def insEvent (n : Counts) (b : Bits) (hor : Time) (horReal : ℝ) (l : Ordered.Offers)
    (o : Cut) (zIns : ℤ) : Prop :=
  let rReal := horReal - o.1
  let r : Time := rReal.toNNReal
  let n' := Ages.Insert.addRing zIns r n
  let b' := Ages.Insert.addBit zIns (n zIns r) true b
  posA n' b' hor l r = o.2 ∧ posJ n' b' hor l r = o.2 + 1 ∧
    ∃ e : ℚ, (0 : ℝ) < (e : ℝ) ∧ ∀ q : ℚ,
      rReal - (e : ℝ) < (q : ℝ) → 0 < (q : ℝ) → (q : ℝ) < rReal →
        posA n' b' hor l (Real.toNNReal (q : ℝ)) = posJ n' b' hor l (Real.toNNReal (q : ℝ))

/-- Insertion count `Y_o` in `{0, 1, 2}`. -/
def meetCount (n : Counts) (b : Bits) (hor : Time) (horReal : ℝ) (l : Ordered.Offers) (o : Cut) : ℝ :=
  (if insEvent n b hor horReal l o o.2 then 1 else 0) +
    (if insEvent n b hor horReal l o (o.2 + 1) then 1 else 0)

/-- Actual meeting by `hor` of the two rightmost winners (rational clock times). -/
def MeetBy (n : Counts) (b : Bits) (hor : Time) (horReal : ℝ) (l : Ordered.Offers) : Prop :=
  ∃ q : ℚ, 0 < (q : ℝ) ∧ (q : ℝ) ≤ horReal ∧
    posA n b hor l (Real.toNNReal (q : ℝ)) = posJ n b hor l (Real.toNNReal (q : ℝ))

/-- `K_*`: largest absolute site reachable at book cut `q` (clock `hor - q`) from `A` or `j`. -/
def reachVal (n : Counts) (b : Bits) (hor : Time) (horReal : ℝ) (l : Ordered.Offers) : ℝ :=
  sSup {r : ℝ | ∃ (q : ℚ) (x st : ℤ), 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ horReal ∧
    (st = l.j ∨ ∃ k : Fin l.size, l.site k = st) ∧
    passage n (marks b) (Real.toNNReal (horReal - (q : ℝ))) hor x st ≠ ⊥ ∧ r = |(x : ℝ)|}

/-- `J_*`: largest chain/decision length on a rational subinterval of `[0, hor]`
from an output site of absolute value at most `K_* + 5`. -/
def stepsVal (n : Counts) (b : Bits) (hor : Time) (horReal : ℝ) (l : Ordered.Offers) : ℝ :=
  let kr := reachVal n b hor horReal l
  sSup {r : ℝ | ∃ (sR tR : ℚ) (x : ℤ) (k : ℕ),
    0 ≤ (sR : ℝ) ∧ (sR : ℝ) ≤ (tR : ℝ) ∧ (tR : ℝ) ≤ horReal ∧
    |(x : ℝ)| ≤ kr + 5 ∧
    chain n (Real.toNNReal (sR : ℝ)) (k + 1) x
      (Ioc (Real.toNNReal (sR : ℝ)) (Real.toNNReal (tR : ℝ))) ∧
    r = ((k + 1 : ℕ) : ℝ)}

/-- Pair `(i, x)` counted by `Z_D`: some rational cut `tQ` in `[i, i+1) ∩ (0, hor)` with
two `History` paths on the original clocks, starting at `p.start = site_k` and `q.start = l.j`
(output end `top = before (-hor)`), visiting `x, x'` at cut layer `lay = before (-(hor - tQ))`
with `|x - x'| ≤ ℓ`, prefixes on `restrict top lay` disjoint (both layers allowed), class
slacks at most `ℓ`. -/
def countedAt (n : Counts) (b : Bits) (hor : Time) (horReal : ℝ) (l : Ordered.Offers)
    (D : ℝ) (i x : ℤ) : Prop :=
  let ell := Real.rpow (Real.log (2 + horReal)) D
  let ax : Cell.AxisZ := (0, Cell.storeField (Cell.fieldOf n b))
  ∃ tQ : ℚ, (i : ℝ) ≤ (tQ : ℝ) ∧ (tQ : ℝ) < (i : ℝ) + 1 ∧ 0 < (tQ : ℝ) ∧ (tQ : ℝ) < horReal ∧
    ∃ (k : Fin l.size) (p q : Shells.History) (x' : ℤ),
      let lay := Shells.before (-(horReal - (tQ : ℝ)))
      let top := Shells.before (-horReal)
      let bot := Shells.before (0 : ℝ)
      p.Across ax none top bot ∧ q.Across ax none top bot ∧
      l.site k = p.start ∧ q.start = l.j ∧
      p.site lay = x ∧ q.site lay = x' ∧ |(x : ℝ) - (x' : ℝ)| ≤ ell ∧
      (p.restrict top lay).Apart (q.restrict top lay) none ∧
      mAVal n b hor l - (l.offer k + (p.reward : ℝ)) ≤ ell ∧
      mJVal n b hor l - (q.reward : ℝ) ≤ ell

end PriceSample

/-- Shared clock hypothesis on `good`: measurable, full probability under `P`, and for
every `ω ∈ good` `Graphical.good (N ω)`, no rings at rational times or at `0`, and no
rings at clock cut times `hor - q` for horizon `hor = m^(1+ζ)` and rational `q`. -/
def GoodSet {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : Ω → Counts) (_B : Ω → Bits) (ζ : ℝ) (good : Set Ω) : Prop :=
  MeasurableSet good ∧ (∀ᵐ ω ∂P, ω ∈ good) ∧
    (∀ ω ∈ good, Graphical.good (N ω)) ∧
    (∀ ω ∈ good, ∀ (a : ℤ) (q : ℚ), ¬ Graphical.ring (N ω) a (Real.toNNReal (q : ℝ))) ∧
    (∀ ω ∈ good, ∀ (a : ℤ), ¬ Graphical.ring (N ω) a 0) ∧
    (∀ ω ∈ good, ∀ (a : ℤ) (m : ℕ) (q : ℚ),
      ¬ Graphical.ring (N ω) a (Real.toNNReal (((m : ℝ) ^ (1 + ζ)) - (q : ℝ))))

/-- The physical `Exchange.Family` on one clock space with counts `N` and bits `B`.
Off `good` every real field is 0 and `meets`, `counted` are empty. Use together with `GoodSet`. -/
def priceFamily {Ω : Type*} [MeasurableSpace Ω] (N : Ω → Counts) (B : Ω → Bits)
    (α : ℝ) (W : ℕ → ℝ) (ζ g : ℝ) (good : Set Ω) : Family Ω where
  α := α
  W := W
  ζ := ζ
  g := g
  sample := fun n l =>
    let horReal : ℝ := (n : ℝ) ^ (1 + ζ)
    let hor : Time := horReal.toNNReal
    { price := fun o ω => if ω ∈ good then
        let r : Time := (horReal - o.1).toNNReal
        ∫ bp in PriceSample.priceSet (N ω) (B ω) r hor l o,
          PriceSample.priceInt (N ω) (B ω) r hor l o bp else 0
      capped := fun L o ω => if ω ∈ good then
        let r : Time := (horReal - o.1).toNNReal
        ∫ bp in PriceSample.priceSet (N ω) (B ω) r hor l o,
          PriceSample.cappedInt (N ω) (B ω) r hor l o L bp else 0
      meeting := fun o ω => if ω ∈ good then
        PriceSample.meetCount (N ω) (B ω) hor horReal l o else 0
      meets := {ω | ω ∈ good ∧ PriceSample.MeetBy (N ω) (B ω) hor horReal l}
      counted := fun D => {z : (ℤ × ℤ) × Ω |
        z.2 ∈ good ∧ PriceSample.countedAt (N z.2) (B z.2) hor horReal l D z.1.1 z.1.2}
      reach := fun ω => if ω ∈ good then
        PriceSample.reachVal (N ω) (B ω) hor horReal l else 0
      steps := fun ω => if ω ∈ good then
        PriceSample.stepsVal (N ω) (B ω) hor horReal l else 0 }

end TetrominoDeposition.Exchange
