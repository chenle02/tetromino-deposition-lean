/-
Le Chen. The base total at one ring for the upright bar, and the sum of the two orders of
launch and shift over all sites. Statements only. EDGE-FIRST ONLY, as in T:sh-order. Book,
Chapter 20 (E:sh-bar-I) for the model, for the table and the integrand, for the pairing of the
departures and for the ties. One-cell versions, in Exchange/PriceIdentity:
`exists_dA_dJ_below_jUp` (StayBelow.lean), `gBot_eq_kBotJ_of_ring` (RingStep.lean),
`exists_below_gBot_eq_gvBot` (BelowStep.lean), `launchLabel_eq_of_noTie4` (LabelTie.lean),
`E_sum_sub_eq_pint`, `pintOf_eq_priceInt` (ArrSum.lean). The rules for one launch are
`ShiftLaunchLeft`, `ShiftLaunchRight`, `TotalLeft`, `TotalRight` and `LaunchTranspose`. `gSup
F H` is the best value of `F y + H y`. Prices with a tie are left out. They lie in
`tiePrices l`, the offers plus the integers, which is countable and the same for all clocks,
cuts and sites, since the rewards 4 and 3 are integers.
-/
module

public import TetrominoDeposition.Bar.InsertTarget
public import TetrominoDeposition.Exchange.PriceIdentity.SiteTies

@[expose] public section
noncomputable section

open Set
open scoped NNReal Classical

namespace TetrominoDeposition.Bar

open Graphical Cell
open Exchange.PriceSample (shiftArr)
open Exchange.PriceIdentity (gSup tiePrices)

/-- Best total when the shift comes first and the launch at `a` second. -/
def lastBot (a : ℤ) (F H : ℤ → WithBot ℝ) (lab : ℤ → Option Bool) : WithBot ℝ :=
  gSup (launchArr stay move a (shiftArr F lab)) H

/-- Best total when the launch at `a` comes first and the shift second. -/
def firstBot (a : ℤ) (F H : ℤ → WithBot ℝ) (lab : ℤ → Option Bool) : WithBot ℝ :=
  gSup (shiftArr (launchArr stay move a F) (launchLab move a F lab)) H

/-- Just below a ring of `a` the arrivals are those at the ring after a launch at `a`. -/
def ArrivalsBelow : Prop :=
  ∀ n : Counts, good n → ∀ (u hor : Time) (a : ℤ), u ≤ hor → ring n a u → ∀ l : Ordered.Offers,
    ∃ s₀ : Time, s₀ < u ∧ ∀ s : Time, s₀ < s → s < u → ∀ y : ℤ,
      dA n edgeMarks s hor l y = launchArr stay move a (dA n edgeMarks u hor l) y ∧
      dJ n edgeMarks s hor l y = launchArr stay move a (dJ n edgeMarks u hor l) y

/-- At a ring of `a` the base total is the one with the shift first, for every price. -/
def BaseAtRing : Prop :=
  ∀ n : Counts, good n → ∀ (u hor : Time) (a : ℤ), ring n a u →
    ∀ (l : Ordered.Offers) (bp : ℝ),
      baseBot n edgeMarks u hor l bp =
        lastBot a (fArr n edgeMarks u hor l bp) (hOpen n u) (labAt n edgeMarks u hor l bp)

/-- Just below a ring of `a` the base total is the one with the launch first, for every price
without a tie. -/
def BaseBelow : Prop :=
  ∀ n : Counts, good n → ∀ (u hor : Time) (a : ℤ), u ≤ hor → ring n a u → ∀ l : Ordered.Offers,
    ∀ bp ∉ tiePrices l, ∃ s₀ : Time, s₀ < u ∧ ∀ s : Time, s₀ < s → s < u →
      baseBot n edgeMarks s hor l bp =
        firstBot a (fArr n edgeMarks u hor l bp) (hOpen n u) (labAt n edgeMarks u hor l bp)

/-- Summed over the sites of the launch, the gain of the first order over the second is the
integrand of the price summed over the cuts. Only finitely many sites count, and prices with
a tie are left out. -/
def JumpSum : Prop :=
  ∀ n : Counts, good n → ∀ r hor : Time, r ≤ hor → ∀ l : Ordered.Offers,
    (∀ k : Fin l.size, l.site k < l.j) →
    ∀ bp ∉ tiePrices l, ∃ S : Finset ℤ,
      let F := fArr n edgeMarks r hor l bp
      let lab := labAt n edgeMarks r hor l bp
      let H := hMax n edgeMarks r
      (∀ a ∉ S, lastBot a F H lab = baseBot n edgeMarks r hor l bp ∧
        firstBot a F H lab = baseBot n edgeMarks r hor l bp) ∧
      (∀ (t : ℝ), ∀ z ∉ S, bp ∉ priceSet move n edgeMarks r hor l (t, z)) ∧
      ∀ t : ℝ, ∑ a ∈ S, (WithBot.unbotD 0 (lastBot a F H lab) -
          WithBot.unbotD 0 (firstBot a F H lab)) =
        ∑ z ∈ S, if bp ∈ priceSet move n edgeMarks r hor l (t, z) then
          priceInt stay move n edgeMarks r hor l (t, z) bp else 0

end TetrominoDeposition.Bar
