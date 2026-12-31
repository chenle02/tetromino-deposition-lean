/-
Le Chen. Price and meeting identities with horizon, slack and time-cell length as
parameters (book Chapter 19, section S:mix-c4 "Cut operations on the sticky clock",
proposition P:mix-c4 at, with its cited labels L:tt-cut-price, L:tt-integrals, S:tt-neighbors,
S:tt-price and S:tt-weight of Chapter 16; the inputs L:mix-profile / E:mix-9 and P:mix-c1 stay with
the consumers). Also the parameterized restatement of Family.N and GoodSet (horizon function `hor n`
in place of n^(1+ζ)). Statement only: no proof of PriceIdentitiesParam is claimed. No constant, no
∀ᶠ on size (explicit ∀ n), no mesh.
-/
module

public import TetrominoDeposition.Exchange.PriceCoresTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange

open Graphical Cell

universe u

/-- Counted-encounter predicate with separate slack cap `ellS` (for both class
slacks) and site-distance cap `ellX` and cell length `cell`. At the book's
sticky-horizon caps `ellS = log(2+N)^D / d` and `ellX = log(2+N)^D` the slacks
carry `1/d` while sites do not; `cell = 1/α` gives sticky-length cells.
With `ellS = ellX = log(2+horReal)^D` and `cell = 1` it is `PriceSample.countedAt`. -/
def countedAtP (n : Counts) (b : Bits) (hor : Time) (horReal ellS ellX cell : ℝ)
    (l : Ordered.Offers) (i x : ℤ) : Prop :=
  let ax : Cell.AxisZ := (0, Cell.storeField (Cell.fieldOf n b))
  ∃ tQ : ℚ, cell * (i : ℝ) ≤ (tQ : ℝ) ∧ (tQ : ℝ) < cell * ((i : ℝ) + 1) ∧
    0 < (tQ : ℝ) ∧ (tQ : ℝ) < horReal ∧
    ∃ (k : Fin l.size) (p q : Shells.History) (x' : ℤ),
      let lay := Shells.before (-(horReal - (tQ : ℝ)))
      let top := Shells.before (-horReal)
      let bot := Shells.before (0 : ℝ)
      p.Across ax none top bot ∧ q.Across ax none top bot ∧
      l.site k = p.start ∧ q.start = l.j ∧
      p.site lay = x ∧ q.site lay = x' ∧ |(x : ℝ) - (x' : ℝ)| ≤ ellX ∧
      (p.restrict top lay).Apart (q.restrict top lay) none ∧
      PriceSample.mAVal n b hor l - (l.offer k + (p.reward : ℝ)) ≤ ellS ∧
      PriceSample.mJVal n b hor l - (q.reward : ℝ) ≤ ellS

/-- Shared good-clock set with explicit horizon function `hor` in place of
`m^(1+ζ)`: measurable, full probability, `Graphical.good`, no rings at rational
times or at `0`, and no rings at `hor m - q` for rational `q`. With
`hor = fun m => (m : ℝ) ^ (1 + ζ)` this is definitionally `GoodSet`. -/
def GoodSetP {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : Ω → Graphical.Counts) (_B : Ω → Bits) (hor : ℕ → ℝ) (good : Set Ω) : Prop :=
  MeasurableSet good ∧ (∀ᵐ ω ∂P, ω ∈ good) ∧
    (∀ ω ∈ good, Graphical.good (N ω)) ∧
    (∀ ω ∈ good, ∀ (a : ℤ) (q : ℚ), ¬ Graphical.ring (N ω) a (Real.toNNReal (q : ℝ))) ∧
    (∀ ω ∈ good, ∀ (a : ℤ), ¬ Graphical.ring (N ω) a 0) ∧
    (∀ ω ∈ good, ∀ (a : ℤ) (m : ℕ) (q : ℚ),
      ¬ Graphical.ring (N ω) a (Real.toNNReal (hor m - (q : ℝ))))

/-- Parameterized cut family (`Family` with explicit horizon function `N = hor`
and slack-cap, site-cap and cell parameters recorded for `priceFamilyP`). -/
structure PFamily (Ω : Type*) where
  α : ℝ
  hor : ℕ → ℝ
  W : ℕ → ℝ
  g : ℝ
  slackCap : ℕ → ℝ → ℝ
  siteCap : ℕ → ℝ → ℝ
  cell : ℝ
  sample : ℕ → Ordered.Offers → Sample Ω

namespace PFamily

variable {Ω : Type*} [MeasurableSpace Ω] (F : PFamily Ω) (P : Measure Ω)

/-- Horizon at size n (generalizes `Family.N`). -/
def N (F : PFamily Ω) (n : ℕ) : ℝ := F.hor n

/-- Cut measure `α dt` on `(0, N n)` times counting measure in z (`α dt = dt`). -/
def ν (F : PFamily Ω) (n : ℕ) : Measure Cut := cuts F.α (F.N n)

/-- For all sizes `n` and all allowed lists (explicit `∀ n`, no `∀ᶠ`). -/
def UniformlyAll (F : PFamily Ω) (Q : ℕ → Sample Ω → Prop) : Prop :=
  ∀ n : ℕ, ∀ l : Ordered.Offers, l.allowed n (F.W n) F.g → Q n (F.sample n l)

/-- Meeting identity `L:tt-integrals` (`E:tt-meeting`) for all sizes and allowed
lists (`y_j` is the first meeting probability, integrated over cut measure). -/
def MeetingIdentity (F : PFamily Ω) (P : Measure Ω) : Prop :=
  F.UniformlyAll fun n s =>
    ∫⁻ ω, ∫⁻ o, ENNReal.ofReal (s.meeting o ω) ∂F.ν n ∂P = P s.meets

end PFamily

/-- Price sample family with parameters `hor` (horizon at size n), `slackCap`
(slack cap as a function of `n` and `D`), `siteCap` (site-distance cap as a function
of `n` and `D`) and `cell`. Off `good` all real fields are `0` and `meets`, `counted`
empty. With `hor m = m^(1+ζ)`, `slackCap n D = siteCap n D = log(2 + hor n)^D` and
`cell = 1` every `sample` equals that of `priceFamily N B α W ζ g good`. -/
def priceFamilyP {Ω : Type*} [MeasurableSpace Ω] (N : Ω → Counts) (B : Ω → Bits)
    (α : ℝ) (hor : ℕ → ℝ) (W : ℕ → ℝ) (g : ℝ)
    (slackCap siteCap : ℕ → ℝ → ℝ) (cell : ℝ) (good : Set Ω) : PFamily Ω where
  α := α
  hor := hor
  W := W
  g := g
  slackCap := slackCap
  siteCap := siteCap
  cell := cell
  sample := fun n l =>
    let horReal : ℝ := hor n
    let horT : Time := horReal.toNNReal
    { price := fun o ω => if ω ∈ good then
        let r : Time := (horReal - o.1).toNNReal
        ∫ bp in PriceSample.priceSet (N ω) (B ω) r horT l o,
          PriceSample.priceInt (N ω) (B ω) r horT l o bp else 0
      capped := fun L o ω => if ω ∈ good then
        let r : Time := (horReal - o.1).toNNReal
        ∫ bp in PriceSample.priceSet (N ω) (B ω) r horT l o,
          PriceSample.cappedInt (N ω) (B ω) r horT l o L bp else 0
      meeting := fun o ω => if ω ∈ good then
        PriceSample.meetCount (N ω) (B ω) horT horReal l o else 0
      meets := {ω | ω ∈ good ∧ PriceSample.MeetBy (N ω) (B ω) horT horReal l}
      counted := fun D => {z : (ℤ × ℤ) × Ω |
        z.2 ∈ good ∧ countedAtP (N z.2) (B z.2) horT horReal
          (slackCap n D) (siteCap n D) cell l z.1.1 z.1.2}
      reach := fun ω => if ω ∈ good then
        PriceSample.reachVal (N ω) (B ω) horT horReal l else 0
      steps := fun ω => if ω ∈ good then
        PriceSample.stepsVal (N ω) (B ω) horT horReal l else 0 }

/-- Unlaunched shifted maximum `G_b` value (`gBase` formula, inlined from
`PriceSample` primitives so the target needs no proof-module import). -/
def gBaseP (n : Counts) (b : Bits) (r hor : Time) (l : Ordered.Offers) (bp : ℝ) : ℝ :=
  WithBot.unbotD 0 (sSup (Set.range (fun y : ℤ =>
    PriceSample.shiftArr (PriceSample.fArr n b r hor l bp)
      (PriceSample.labAt n b r hor l bp) y + PriceSample.hMax n b r y)))

/-- Mean change of the translated maximum over horizon `H` (`meanChange` formula). -/
def meanChangeP {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Counts)
    (B : Ω → Bits) (H : ℝ) (l : Ordered.Offers) (bp : ℝ) : ℝ :=
  ∫ ω, (gBaseP (N ω) (B ω) H.toNNReal H.toNNReal l bp -
    gBaseP (N ω) (B ω) 0 H.toNNReal l bp) ∂P

/-- Untruncated price density at horizon `H` (`priceDens` formula). -/
def priceDensP (N : Ω → Counts) (B : Ω → Bits) (good : Set Ω) (H : ℝ)
    (l : Ordered.Offers) (q : (Cut × Ω) × ℝ) : ℝ≥0∞ :=
  if q.1.2 ∈ good ∧ q.2 ∈ PriceSample.priceSet (N q.1.2) (B q.1.2)
      (H - q.1.1.1).toNNReal H.toNNReal l q.1.1 then
    ENNReal.ofReal (PriceSample.priceInt (N q.1.2) (B q.1.2)
      (H - q.1.1.1).toNNReal H.toNNReal l q.1.1 q.2) else 0

/-- Cut-price identity (`L:tt-cut-price` / `CutIdentity` form) at cut measure `α`
and horizon `H`: for almost every price cutoff `bp`, the integrated untruncated
price density over cuts equals `ofReal` of the mean change. -/
def CutIdentityP {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Counts)
    (B : Ω → Bits) (good : Set Ω) (α H : ℝ) (l : Ordered.Offers) : Prop :=
  ∀ᵐ bp : ℝ, 0 ≤ meanChangeP P N B H l bp ∧
    ∫⁻ o, ∫⁻ ω, priceDensP N B good H l ((o, ω), bp) ∂P ∂cuts α H =
      ENNReal.ofReal (meanChangeP P N B H l bp)

/-- Length density (`lengthDens` formula) at horizon `H`. -/
def lengthDensP (N : Ω → Counts) (B : Ω → Bits) (H : ℝ) (l : Ordered.Offers)
    (bp r : ℝ) (z : ℤ) (ω : Ω) : ℝ≥0∞ :=
  if bp ∈ PriceSample.priceSet (N ω) (B ω) r.toNNReal H.toNNReal l (H - r, z) then
    ENNReal.ofReal (PriceSample.priceInt (N ω) (B ω) r.toNNReal H.toNNReal l (H - r, z) bp)
  else 0

/-- D1: price and meeting identities on the parameterized family. No constants
(the identity is exact; `α` enters the cut measure only through `ofReal α`), no
`∀ᶠ` (explicit `∀ n` for every size `n`, and explicit cell parameter `cell`).
Clauses:
(1) cut identity (`L:tt-cut-price` / `P:mix-c4` cut identity at cut `s = 0`) at `hor n` for
  every `n` and every list with all sites `< l.j`; the later-cut identity (`E:tt-tail-cut` for
  `t ≥ s`, `s > 0`, needed in `L:mix-long`) is a separate statement;
(2) continuation-length identity (its exact re-indexing) at `hor n` for every `n`;
(3) `FirstMeetingCount` on `good` at horizon `hor n` (`S:tt-price`, `P:mix-c4`
    first meeting count);
(4) square price identity `x_j = 1/2 (E Δ_{j+1}² - E Δ_j²)` (`L:tt-integrals`,
    `PriceGeneratorCore` form) at `hor n` for every `n`;
(5) meeting identity (`E:tt-meeting` / `Family.MeetingIdentity`) for all `n`;
(6) `Sample.Regular` and `P:mix-c4` caps `meeting ≤ 2` for every `n` and `l`
(`0 ≤ meeting` and `X_o^L ≤ 4L²` for `L > 0` are fields of `Regular`). -/
def PriceIdentitiesParam : Prop :=
  ∀ (hor : ℕ → ℝ) (W : ℕ → ℝ) (g : ℝ) (slackCap siteCap : ℕ → ℝ → ℝ) (cell : ℝ),
    0 < cell → (∀ n, 0 ≤ hor n) → ∀ (α : unitInterval), 0 < (α : ℝ) →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Graphical.Counts) (B : Ω → Bits) (good : Set Ω),
      MarkedClocks α P N B → GoodSetP P N B hor good →
      let F := priceFamilyP N B (α : ℝ) hor W g slackCap siteCap cell good
      (∀ n : ℕ, ∀ l : Ordered.Offers, (∀ k : Fin l.size, l.site k < l.j) →
        CutIdentityP P N B good (α : ℝ) (hor n) l) ∧
      (∀ n : ℕ, ∀ l : Ordered.Offers, (∀ k : Fin l.size, l.site k < l.j) →
        ∀ᵐ bp : ℝ, 0 ≤ meanChangeP P N B (hor n) l bp ∧
          ENNReal.ofReal (α : ℝ) * ∫⁻ r in Ioo (0 : ℝ) (hor n),
            ∫⁻ ω, (∑' z : ℤ, lengthDensP N B (hor n) l bp r z ω) ∂P =
            ENNReal.ofReal (meanChangeP P N B (hor n) l bp)) ∧
      (∀ n : ℕ, ∀ l : Ordered.Offers, l.allowed n (W n) g →
        ∀ ω ∈ good,
          PriceIdentity.totalWinCount (N ω) (B ω) (hor n).toNNReal l =
            (if PriceSample.MeetBy (N ω) (B ω) (hor n).toNNReal (hor n) l
              then (1 : ℝ≥0∞) else 0)) ∧
      (∀ n : ℕ, ∀ (A : Finset ℤ) (hA : A.Nonempty) (f : ℤ → ℝ) (j : ℤ),
        A ⊆ Finset.Icc (-(n : ℤ)) 0 → A.max' hA = 0 → 0 < j → j ≤ (n : ℤ) →
        (Gaussian.FlatSide.experiment A hA f j).allowed n (W n) g →
        (∫ o, ∫ ω, (F.sample n (Gaussian.FlatSide.experiment A hA f j)).price o ω ∂P ∂F.ν n) =
          (1/2 : ℝ) * (
            (∫ ω, (Gaussian.offered A hA f
                (fun i => lineScore (N ω) (marks (B ω)) i
                  (initialWindow (hor n).toNNReal) .output 0) -
              lineScore (N ω) (marks (B ω)) (j+1)
                (initialWindow (hor n).toNNReal) .output 0) ^ 2 ∂P) -
            (∫ ω, (Gaussian.offered A hA f
                (fun i => lineScore (N ω) (marks (B ω)) i
                  (initialWindow (hor n).toNNReal) .output 0) -
              lineScore (N ω) (marks (B ω)) j
                (initialWindow (hor n).toNNReal) .output 0) ^ 2 ∂P))) ∧
      F.MeetingIdentity P ∧
      (∀ n : ℕ, ∀ l : Ordered.Offers, (F.sample n l).Regular ∧
        ∀ (o : Cut) (ω : Ω), (F.sample n l).meeting o ω ≤ 2)

end TetrominoDeposition.Exchange
