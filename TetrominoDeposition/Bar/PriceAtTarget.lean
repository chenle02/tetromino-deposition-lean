/-
Le Chen. The price formula of the upright bar at one fixed price, ties included, and the
increments of the excess functions that L:sh-i8 reads at lattice prices. Statements only.
EDGE-FIRST ONLY, as in T:sh-order. Book, Chapter 20 (E:sh-bar-I) for the model; for the
formula and its ties; for the use in L:sh-i8. One-cell version: `Cell.Competition.excess_gain`
(Cell/IncrementGain.lean), an inequality at integer prices. The book has an equality at every
price; so do these statements. A tie goes to the list. Units 10 and 13 leave out the prices
with a tie, and their table is not right there: a neighbour offered an equal score keeps its
label in `launchLab`.
-/
module

public import TetrominoDeposition.Bar.RingTarget
public import TetrominoDeposition.Bar.ScoreTarget

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Bar

open Graphical Cell
open Exchange.PriceSample (shiftArr)
open Exchange.PriceIdentity (gSup)

universe u

/-- The class of the better of two scores, `A` of the list and `J` of the singleton at price
`bp`. A tie goes to the list, and a site that neither reaches has no class. -/
def tieLab (A J : ℤ → WithBot ℝ) (bp : ℝ) (y : ℤ) : Option Bool :=
  if max (A y) (J y + (bp : WithBot ℝ)) = ⊥ then none
  else if A y < J y + (bp : WithBot ℝ) then some false else some true

/-- Best total when the launch at `a` comes first and the shift second. The launch acts on the
two classes apart, and they are compared after it. -/
def tieFirst (a : ℤ) (A J H : ℤ → WithBot ℝ) (bp : ℝ) : WithBot ℝ :=
  let A' := launchArr stay move a A
  let J' := launchArr stay move a J
  gSup (shiftArr (fun y => max (A' y) (J' y + (bp : WithBot ℝ))) (tieLab A' J' bp)) H

/-- The gain at the boundary `z`, `z + 1` at the fixed price `bp`: the two terms of
E:sh-bar-price-I7a with equality allowed at the site `z` of the list and in the first indicator. -/
def tieGain (n : Counts) (r hor : Time) (l : Ordered.Offers) (bp : ℝ) (z : ℤ) : ℝ :=
  let lab := labAt n edgeMarks r hor l bp
  let u := uVal n edgeMarks r hor l (0, z) bp
  let w := wVal n edgeMarks r hor l (0, z) bp
  let H := hMax n edgeMarks r
  let G := fun a => WithBot.unbotD 0
    (tieFirst a (dA n edgeMarks r hor l) (dJ n edgeMarks r hor l) H bp)
  if lab z = some true ∧ lab (z + 1) = some false then
    max (min (u + move) w + WithBot.unbotD 0 (H (if w ≤ u + move then z + 1 else z)) - G z) 0 +
      max (min u (w + move) + WithBot.unbotD 0 (H (if u < w + move then z - 1 else z)) -
        G (z + 1)) 0
  else 0

/-- Just below a ring of `a` the base total is the one with the launch first, for every price. -/
def TieBelow : Prop :=
  ∀ n : Counts, good n → ∀ (u hor : Time) (a : ℤ), u ≤ hor → ring n a u → ∀ l : Ordered.Offers,
    ∃ s₀ : Time, s₀ < u ∧ ∀ s : Time, s₀ < s → s < u → ∀ bp : ℝ,
      baseBot n edgeMarks s hor l bp =
        tieFirst a (dA n edgeMarks u hor l) (dJ n edgeMarks u hor l) (hOpen n u) bp

/-- Summed over the sites of the launch, the gain of the first order over the second is the gain
summed over the boundaries, for every price. Only finitely many sites count. -/
def TieSum : Prop :=
  ∀ n : Counts, good n → ∀ r hor : Time, r ≤ hor → ∀ l : Ordered.Offers,
    (∀ k : Fin l.size, l.site k < l.j) → ∀ bp : ℝ, ∃ S : Finset ℤ,
      let H := hMax n edgeMarks r
      let last := fun a => lastBot a (fArr n edgeMarks r hor l bp) H (labAt n edgeMarks r hor l bp)
      let first := fun a => tieFirst a (dA n edgeMarks r hor l) (dJ n edgeMarks r hor l) H bp
      (∀ a ∉ S, last a = baseBot n edgeMarks r hor l bp ∧
        first a = baseBot n edgeMarks r hor l bp ∧ tieGain n r hor l bp a = 0) ∧
      ∑ a ∈ S, (WithBot.unbotD 0 (last a) - WithBot.unbotD 0 (first a)) =
        ∑ z ∈ S, tieGain n r hor l bp z

/-- The formula at one price, for every price: the mean gain over the horizon is the increment
of the mean excess of the list over the singleton when the singleton moves one step right. -/
def BarPriceAt : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts),
    Clocks P N → ∀ (hor : Time) (A : Finset ℤ) (hA : A.Nonempty) (f : ℤ → ℝ) (j : ℤ),
      (∀ i ∈ A, i < j) → ∀ bp : ℝ,
      let l := Gaussian.FlatSide.experiment A hA f j
      let U := fun i : ℤ => ∫ ω, max (Gaussian.offered A hA f (barScore (N ω) hor) -
        barScore (N ω) hor i - bp) 0 ∂P
      U j ≤ U (j + 1) ∧
        ∫⁻ s in Ioc (0 : ℝ) hor, ∫⁻ ω, ∑' z : ℤ,
          ENNReal.ofReal (tieGain (N ω) s.toNNReal hor l bp z) ∂P =
            ENNReal.ofReal (U (j + 1) - U j)

/-- The excess function `U_m(a)` of the bar: the mean of `(S(0) - S(m) - a)_+`. -/
def barExcess {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Counts) (hor : Time)
    (m : ℕ) (a : ℝ) : ℝ :=
  ∫ ω, max (barScore (N ω) hor 0 - barScore (N ω) hor m - a) 0 ∂P

/-- The increment of the excess function at a fixed price, for the two starts `0` and `m`. The
lattice prices of L:sh-i8 are among the prices `a`. -/
def BarExcessGain : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts),
    Clocks P N → ∀ (hor : Time) (m : ℕ), 1 ≤ m → ∀ a : ℝ,
      barExcess P N hor m a ≤ barExcess P N hor (m + 1) a ∧
        ∫⁻ s in Ioc (0 : ℝ) hor, ∫⁻ ω, ∑' z : ℤ, ENNReal.ofReal
          (tieGain (N ω) s.toNNReal hor ⟨1, Nat.one_pos, fun _ => 0, fun _ => 0, m⟩ a z) ∂P =
            ENNReal.ofReal (barExcess P N hor (m + 1) a - barExcess P N hor m a)

end TetrominoDeposition.Bar
