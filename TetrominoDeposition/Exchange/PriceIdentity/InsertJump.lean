/-
Le Chen. The jump of the translated maximum at a ring, and its value for the clocks with one
more launch put in at `(a, r)`: it is `jumpAt` of the clocks without that launch, since
the arrivals, the labels and the continuation before `r` do not see it.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.JumpMean
public import TetrominoDeposition.Exchange.PriceIdentity.SiteTies
public import TetrominoDeposition.Exchange.PriceIdentity.InsertGen
public import TetrominoDeposition.Exchange.PriceIdentity.DecodeCongr

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable

/-- The translated maximum at the ring of `a` at `u` minus its value just before. -/
def ringJump (n : Counts) (b : Bits) (u hor : Time) (l : Ordered.Offers) (bp : ℝ) (a : ℤ) : ℝ :=
  WithBot.unbotD 0 (gBot n b u hor l bp) -
    WithBot.unbotD 0 (BelowMeas.gLeftBot n b u a hor l bp)

variable {n : Counts} {b : Bits} {r hor : Time} {l : Ordered.Offers} {bp : ℝ}

/-- The arrivals at the cut `r` do not see a launch put in at `r`. -/
lemma fArr_insert (hn : regular n) (a : ℤ) (m : Bool) (l : Ordered.Offers) (bp : ℝ) :
    PriceSample.fArr (Ages.Insert.addRing a r n) (Ages.Insert.addBit a (n a r) m b) r hor l bp =
      PriceSample.fArr n b r hor l bp := by
  funext y
  unfold PriceSample.fArr
  rw [dA_eq_avoid_gen hn l y, dJ_eq_avoid_gen hn l y]

/-- The labels at the cut `r` do not see a launch put in at `r`. -/
lemma labAt_insert (hn : regular n) (a : ℤ) (m : Bool) (l : Ordered.Offers) (bp : ℝ) :
    PriceSample.labAt (Ages.Insert.addRing a r n) (Ages.Insert.addBit a (n a r) m b) r hor l bp =
      PriceSample.labAt n b r hor l bp := by
  funext y
  unfold PriceSample.labAt
  rw [fArr_insert hn a m l bp, dA_eq_avoid_gen hn l y, dJ_eq_avoid_gen hn l y]

/-- Where no clock rings, the continuation before a launch put in at `r` is the old one. -/
lemma hMaxB_insert (hn : good n) (hr0 : 0 < r) (hq : ∀ y : ℤ, ¬ ring n y r) (a : ℤ) (m : Bool) :
    PassBefore.hMaxB (Ages.Insert.addRing a r n) (Ages.Insert.addBit a (n a r) m b) r =
      PriceSample.hMax n b r := by
  funext y
  rw [hMaxB_eq_of_avoid_gen hn.1 y, hMaxB_eq_hMax_of_no_ring hn hr0 hq y]

/-- The jump at a launch put in at `(a, r)` is read from the clocks without it. -/
theorem ringJump_insert (hn : good n) (hr0 : 0 < r) (hr : r ≤ hor) (hq : ∀ y : ℤ, ¬ ring n y r)
    (hbp : bp ∉ tiePrices l) (a : ℤ) (m : Bool) :
    ringJump (Ages.Insert.addRing a r n) (Ages.Insert.addBit a (n a r) m b) r hor l bp a =
      jumpAt n b r hor l bp m a := by
  have hn' : good (Ages.Insert.addRing a r n) := InsertChain.good_addRing hn hr0 hq
  have hra := ring_addRing_self (z := a) hn.1 hr0
  have hmark := Ages.Insert.bit_at (z := a) hn.1 hr0 hq m b
  unfold ringJump jumpAt
  rw [gBot_eq_kBotJ_of_ring hn' hr0 hra hmark l bp,
    gLeftBot_eq_gvBot hn' hr0 hr hmark l bp (fun h => hbp (tieSetU_subset _ _ h)),
    fArr_insert hn.1 a m l bp, labAt_insert hn.1 a m l bp, hMaxB_insert hn hr0 hq a m]

/-- Decoding the clock field keeps the jump at a ring. -/
lemma ringJump_decode (hn : regular n) (hr : r ≤ hor) {a : ℤ} (hra : ring n a r) :
    ringJump (countsOf (fieldOf n b)) (bitsOf hor (fieldOf n b)) r hor l bp a =
      ringJump n b r hor l bp a := by
  unfold ringJump
  rw [gBot_decode_fieldOf hn hr l bp, gLeftBot_decode_fieldOf hn hr a hra l bp]

/-- The jump read from the clock field with a marked launch put in at `(a, r)`. -/
theorem ringJump_insertAt (hn : good n) (hr0 : 0 < r) (hr : r ≤ hor)
    (hq : ∀ y : ℤ, ¬ ring n y r) (hbp : bp ∉ tiePrices l) (a : ℤ) (m : Bool) :
    ringJump (countsOf (insertAt (a, m) r (fieldOf n b)))
        (bitsOf hor (insertAt (a, m) r (fieldOf n b))) r hor l bp a =
      jumpAt n b r hor l bp m a := by
  rw [insertAt_eq_fieldOf_gen hn.1 b a r m,
    ringJump_decode (InsertChain.good_addRing hn hr0 hq).1 hr (ring_addRing_self hn.1 hr0),
    ringJump_insert hn hr0 hr hq hbp a m]

end TetrominoDeposition.Exchange.PriceIdentity
