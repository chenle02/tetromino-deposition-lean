/-
Le Chen. One system at a cut, its six options and two windows. Book, Chapter 16.
Definitions only.
-/
module

public import TetrominoDeposition.Exchange.PriceSampleDefs

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Exchange

open Graphical (Counts)
open Shells

/-- One system: marked clocks, a horizon, a list and a cut o = (t,z).
`axis` is the clock field in coordinates relative to the cut, in backward time. -/
structure System where
  counts : Counts
  bits : Cell.Bits
  hor : ℝ
  list : Ordered.Offers
  cut : Cut
  axis : Cell.AxisZ

namespace System

variable (s : System)

/-- Clock time of the cut. -/
def rest : ℝ := s.hor - s.cut.1

/-- The cut lies inside the horizon, the clocks are regular with no launch at
the cut or at the two ends, and `axis` reads them around the cut. -/
structure Admissible : Prop where
  time : 0 < s.cut.1 ∧ s.cut.1 < s.hor
  good : Graphical.good s.counts
  quiet : ∀ i : ℤ, ∀ t ∈ ({0,s.rest,s.hor} : Set ℝ), ¬ Graphical.ring s.counts i t.toNNReal
  reads : ∀ (t : ℝ) (i : ℤ) (e : Bool), -s.cut.1 ≤ t → t < s.rest →
    (Launch s.axis t (i,e) ↔
      Launch (0,Cell.storeField (Cell.fieldOf s.counts s.bits)) (t - s.rest) (i + s.cut.2,e))

/-- The ordinary maximum M_J. The class A is `true` and the singleton `false`. -/
def best : Bool → ℝ
  | true => PriceSample.mAVal s.counts s.bits s.hor.toNNReal s.list
  | false => PriceSample.mJVal s.counts s.bits s.hor.toNNReal s.list

/-- A path of the class J with its own offer c, under the option o. -/
def Runs (o : ZeroOption) (J : Bool) (p : History) (c : ℝ) : Prop :=
  p.Across s.axis o (before (-s.cut.1)) (before s.rest) ∧
    match J with
    | true => ∃ k : Fin s.list.size, s.list.site k = p.start + s.cut.2 ∧ c = s.list.offer k
    | false => p.start + s.cut.2 = s.list.j ∧ c = 0

/-- Best ordinary arrival of the class J, offers included, at the relative
layer −u and the relative site i. -/
def arrival (u : ℝ) : Bool → ℤ → WithBot ℝ
  | true, i => PriceSample.dA s.counts s.bits (s.rest + u).toNNReal s.hor.toNNReal
      s.list (i + s.cut.2)
  | false, i => PriceSample.dJ s.counts s.bits (s.rest + u).toNNReal s.hor.toNNReal
      s.list (i + s.cut.2)

/-- Best ordinary free continuation from the relative layer u and site i. -/
def exit (u : ℝ) (i : ℤ) : WithBot ℝ :=
  PriceSample.hMax s.counts s.bits (s.rest - u).toNNReal (i + s.cut.2)

/-- X^L at the cut. -/
def capped (L : ℝ) : ℝ :=
  ∫ q in PriceSample.priceSet s.counts s.bits s.rest.toNNReal s.hor.toNNReal s.list s.cut,
    PriceSample.cappedInt s.counts s.bits s.rest.toNNReal s.hor.toNNReal s.list s.cut L q

/-- Y at the cut. -/
def meeting : ℝ := PriceSample.meetCount s.counts s.bits s.hor.toNNReal s.hor s.list s.cut

end System

/-- The six options: E at z, at z+1 or nowhere, then the displacement or not. -/
def sixOptions : Set ZeroOption :=
  {o | ∃ (i : Option ℤ) (d : Bool), o = some (i,d) ∧ (i = none ∨ i = some 0 ∨ i = some 1)}

/-- Two windows at the relative layers −u and w, and a region between them. -/
structure WindowPair where
  u : ℝ
  w : ℝ
  first : Set ℤ
  second : Set ℤ
  region : Set (ℝ × ℤ)

/-- Every option path of slack at most 5L, relative to the ordinary maximum
of its class, uses both windows and stays in the region on all its layers. -/
def WindowPair.Catches (V : WindowPair) (s : System) (L : ℝ) : Prop :=
  ∀ o ∈ sixOptions, ∀ (J : Bool) (p : History) (c : ℝ), s.Runs o J p c →
    s.best J - 5*L ≤ c + p.reward →
      p.site (before (-V.u)) ∈ V.first ∧ p.site (before V.w) ∈ V.second ∧
      ∀ a, IsLayer o a → before (-V.u) ≤ a → a ≤ before V.w → (time a,p.site a) ∈ V.region

end TetrominoDeposition.Exchange
