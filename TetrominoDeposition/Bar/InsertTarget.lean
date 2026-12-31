/- Le Chen. One inserted ring for the upright bar. Statements only. EDGE-FIRST ONLY, as in
T:sh-order. Book, Chapter 20 (E:sh-bar-I) for the model, for the update at a ring and for `Y_o`.
The marks are constant, so an insertion changes the clocks and moves no mark. One-cell versions:
`passage_eq_of_avoid_gen`, `pO_eq_of_avoid_gen` (Exchange/PriceIdentity/ InsertGen.lean),
`route_Ioc_at_ring` (OneRingPassage.lean), `pO`, `hMaxB`, `pO_eq_top_before`,
`hMaxB_eq_hMax_of_quiet` (PassBefore.lean), `Before`, `passage_to`, `passage_across`
(PriceTable/DoubleRing.lean), `insEvent_value`, `price_regular` (DoubleMeas.lean),
`insEvent_good_meas_of_parts` (RegularAsm.lean). `DoubleRing.top` is the largest element of a set
of integers, vacant if it is empty. The inserted ring may fall on a ring of `n`, at the same site
or at another one. -/
module

public import TetrominoDeposition.Bar.PriceIntTarget
public import TetrominoDeposition.Exchange.PriceTable.DoubleRing

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal Classical

namespace TetrominoDeposition.Bar

open Graphical Cell
open Ages.Insert (addRing)
open Exchange.PriceTable.DoubleRing (top)

universe u

/-- Best reward on the open window `(s, u)`, from `x` at `s` to `y` just before `u`. -/
def passOpen (n : Counts) (s u : Time) (x y : ℤ) : WithBot ℤ :=
  top {q | ∃ cs, Route n edgeMarks s y (Ioo s u) cs x q}

/-- The free continuation just before `u`. -/
def hOpen (n : Counts) (u : Time) (y : ℤ) : WithBot ℝ :=
  sSup (range fun x : ℤ => Option.map (fun q : ℤ => (q : ℝ)) (passOpen n 0 u x y))

/-- The value at a ring of `y` at time `u`: 4 from `y` itself, 3 from each neighbour. -/
def ringValue (n : Counts) (s u : Time) (x y : ℤ) : WithBot ℤ :=
  max (passOpen n s u x y + ((4 : ℤ) : WithBot ℤ))
    (max (passOpen n s u x (y-1) + ((3 : ℤ) : WithBot ℤ))
      (passOpen n s u x (y+1) + ((3 : ℤ) : WithBot ℤ)))

/-- `v` is the value up to a rational time after which `y` does not ring before `u`. -/
def BarBefore (n : Counts) (s u : Time) (x y v : ℤ) : Prop :=
  ∃ p : ℚ, s ≤ Real.toNNReal p ∧ Real.toNNReal p < u ∧
    openCount (n y) u ≤ n y (Real.toNNReal p) ∧
    passage n edgeMarks s (Real.toNNReal p) x y = (v : WithBot ℤ)

/-- The value up to `u`, by whether `y` rings at `u`. -/
def RingValue : Prop :=
  ∀ n : Counts, good n → ∀ s u : Time, s < u → ∀ x y : ℤ,
    passage n edgeMarks s u x y =
      if ring n y u then ringValue n s u x y else passOpen n s u x y

/-- The open value is read at rational times, and the free continuation just before `u` is the
one at any earlier time after which the site does not ring. -/
def OpenByPast : Prop :=
  ∀ n : Counts, good n →
    (∀ s u : Time, s < u → ∀ x y : ℤ, passOpen n s u x y = top {v | BarBefore n s u x y v}) ∧
    ∀ (s u : Time) (y : ℤ), s < u → (∀ v : Time, s < v → v < u → ¬ ring n y v) →
      hOpen n u y = hMax n edgeMarks s y

/-- A window that misses the time of the insertion does not see it. -/
def InsertAvoid : Prop :=
  ∀ n : Counts, good n → ∀ (z : ℤ) (u s t : Time) (x y : ℤ),
    (u ≤ s ∨ t < u → passage (addRing z u n) edgeMarks s t x y = passage n edgeMarks s t x y) ∧
    passOpen (addRing z u n) s u x y = passOpen n s u x y

/-- After an insertion at `z` and time `u`: the value up to `u`, and the value over a window
that contains `u`, both read on the old clocks. -/
def InsertValue : Prop :=
  ∀ n : Counts, good n → ∀ (z : ℤ) (s u : Time), s < u → ∀ x y : ℤ,
    passage (addRing z u n) edgeMarks s u x y =
      (if ring n y u ∨ y = z then ringValue n s u x y else passOpen n s u x y) ∧
    ∀ t : Time, u ≤ t → passage (addRing z u n) edgeMarks s t x y =
      top {q | ∃ w a d : ℤ, passage (addRing z u n) edgeMarks s u x w = (a : WithBot ℤ) ∧
        passage n edgeMarks u t w y = (d : WithBot ℤ) ∧ q = a + d}

/-- The event that the winners meet at the inserted ring is measurable, when the clocks, the
cut and the site of the insertion depend measurably on a point. -/
def InsertMeas : Prop :=
  ∀ (X : Type u) [MeasurableSpace X] (N : X → Counts) (S : Set X) (o : X → Exchange.Cut)
    (z : X → ℤ), Measurable N → MeasurableSet S → (∀ x ∈ S, good (N x)) →
    Measurable o → Measurable z → ∀ (hor : Time) (horReal : ℝ) (l : Ordered.Offers),
      MeasurableSet {x | x ∈ S ∧ insEvent (N x) hor horReal l (o x) (z x)}

/-- Every field of `Sample.Regular` for the family of the bar. -/
def BarRegular : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (W : ℕ → ℝ) (ζ g : ℝ) (good : Set Ω),
    Clocks P N → Exchange.GoodSet P N (fun _ _ => true) ζ good →
    ∀ (n : ℕ) (l : Ordered.Offers), ((barFamily N W ζ g good).sample n l).Regular

end TetrominoDeposition.Bar
