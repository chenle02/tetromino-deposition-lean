/-
Le Chen. Cut times, base total and price integrals for the upright bar. Statements only. The
facts on cut times and on the base total are for any marks. The facts on the prices are
EDGE-FIRST ONLY, as in T:sh-order. Book, Chapter 20 (E:sh-bar-I) for the model, for the
integrand and `X_o`, for the use ("the finite searches stabilize", "joint measurability").
One-cell versions: `passage_left_grid_ev`, `passage_right_grid_ev` (Exchange/PriceTable/
TimeCont.lean), `pvalRWindowJ`, `pvalLWindowJ` (JointPval.lean), `gBot`,
`gBot_isGreatest_of_good`, `gBot_ne_bot_of_good` (PriceIdentity/GBase.lean), `gBase`
(KBot.lean), `priceInt_nonneg`, `price_section_meas`, `priceInt_integrable`, `capped_le_reg`
(PriceTable/CappedLe.lean), `price_meas_reg` (PriceField.lean), `capped_meas_reg`,
`capped_nonneg_reg`, `capped_cap_reg` (CappedField.lean), `priceDens`, `priceDens_meas`,
`ofReal_price` (PriceIdentity/CoreFromCut.lean).

What is used unchanged, being for all marks: `passage_eq_right_end_good`,
`passage_eq_all_of_no_ring_good`, `route_len_le_of_good`, `passage_self_eq`. The finite supports
of `fArr`, of a launch and of a shift are in Bar/PriceBound.lean.
-/
module

public import TetrominoDeposition.Bar.SampleDefs
public import TetrominoDeposition.Exchange.PriceTable.WbMeas
public import TetrominoDeposition.Exchange.PriceTable.TimeCont

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Bar

open Graphical Cell
open Exchange.PriceTable (WbMeas gridTime)

universe u

/-- The scores of the two classes at the cut `r`, after the shift and without a launch. -/
def baseArr (n : Counts) (m : Marks) (r hor : Time) (l : Ordered.Offers) (bp : ℝ) :
    ℤ → WithBot ℝ :=
  Exchange.PriceSample.shiftArr (fArr n m r hor l bp) (labAt n m r hor l bp)

/-- `G_b` at the cut `r`: the best total after the shift, without a launch. -/
def baseBot (n : Counts) (m : Marks) (r hor : Time) (l : Ordered.Offers) (bp : ℝ) : WithBot ℝ :=
  sSup (range fun y : ℤ => baseArr n m r hor l bp y + hMax n m r y)

def baseVal (n : Counts) (m : Marks) (r hor : Time) (l : Ordered.Offers) (bp : ℝ) : ℝ :=
  WithBot.unbotD 0 (baseBot n m r hor l bp)

/-- The integrand of the price at a cut, a clock point and a price, for the horizon `H`. It is
zero off `good` and off the prices of the cut. -/
def barDens {Ω : Type*} (N : Ω → Counts) (good : Set Ω) (H : ℝ) (l : Ordered.Offers)
    (q : (Exchange.Cut × Ω) × ℝ) : ℝ≥0∞ :=
  if q.1.2 ∈ good ∧
      q.2 ∈ priceSet move (N q.1.2) edgeMarks (H - q.1.1.1).toNNReal H.toNNReal l q.1.1 then
    ENNReal.ofReal (priceInt stay move (N q.1.2) edgeMarks (H - q.1.1.1).toNNReal
      H.toNNReal l q.1.1 q.2)
  else 0

/-- A cut time may be replaced by the dyadic times just above it. -/
def GridPassage : Prop :=
  ∀ (n : Counts) (m : Marks), good n → ∀ (r : ℝ), 0 ≤ r → ∀ x y : ℤ,
    (∀ t : Time, r < (t : ℝ) → ∀ᶠ k : ℕ in atTop,
      passage n m r.toNNReal t x y = passage n m (gridTime k r) t x y) ∧
    ∀ a : Time, a ≤ r.toNNReal → ∀ᶠ k : ℕ in atTop,
      passage n m a (gridTime k r) x y = passage n m a r.toNNReal x y

/-- The path rewards before and after a random cut time have measurable models. -/
def CutScoresMeas : Prop :=
  ∀ (X : Type u) [MeasurableSpace X] (N : X → Counts) (M : X → Marks) (R : X → ℝ) (S : Set X),
    Measurable N → Measurable M → Measurable R → MeasurableSet S → (∀ x ∈ S, good (N x)) →
    ∀ y z : ℤ,
      (∀ hor : Time, Nonempty (WbMeas S fun x => pval (N x) (M x) (R x).toNNReal hor y z)) ∧
      Nonempty (WbMeas S fun x => pval (N x) (M x) 0 (R x).toNNReal y z)

/-- On good clocks the base total is attained, and before the horizon it is not vacant. -/
def BaseAttained : Prop :=
  ∀ (n : Counts) (m : Marks), good n → ∀ (r hor : Time) (l : Ordered.Offers) (bp : ℝ),
    {y | baseArr n m r hor l bp y ≠ ⊥}.Finite ∧
    IsGreatest (range fun y : ℤ => baseArr n m r hor l bp y + hMax n m r y)
      (baseBot n m r hor l bp) ∧
    (r ≤ hor → baseBot n m r hor l bp ≠ ⊥)

/-- At a fixed cut the integrand is measurable, nonnegative and integrable over the prices. -/
def PriceSection : Prop :=
  ∀ n : Counts, good n → ∀ (r hor : Time) (l : Ordered.Offers) (o : Exchange.Cut),
    MeasurableSet (priceSet move n edgeMarks r hor l o) ∧
    Measurable (priceInt stay move n edgeMarks r hor l o) ∧
    (∀ bp, 0 ≤ priceInt stay move n edgeMarks r hor l o bp) ∧
    IntegrableOn (priceInt stay move n edgeMarks r hor l o)
      (priceSet move n edgeMarks r hor l o)

/-- The density is measurable in the cut, the clocks and the price together. -/
def BarDensMeas : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (N : Ω → Counts) (S : Set Ω),
    Measurable N → MeasurableSet S → (∀ ω ∈ S, good (N ω)) →
    ∀ (H : ℝ) (l : Ordered.Offers), Measurable (barDens N S H l)

/-- The price of a cut is the integral of the density. -/
def PriceIsDens : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (W : ℕ → ℝ) (ζ g : ℝ) (good : Set Ω),
    Clocks P N → Exchange.GoodSet P N (fun _ _ => true) ζ good →
    ∀ (n : ℕ) (l : Ordered.Offers) (o : Exchange.Cut) (ω : Ω),
      ENNReal.ofReal (((barFamily N W ζ g good).sample n l).price o ω) =
        ∫⁻ bp, barDens N good ((n : ℝ) ^ (1 + ζ)) l ((o, ω), bp)

/-- The fields of the family on the price and on its truncation. -/
def FamilyPrice : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (W : ℕ → ℝ) (ζ g : ℝ) (good : Set Ω),
    Clocks P N → Exchange.GoodSet P N (fun _ _ => true) ζ good →
    ∀ (n : ℕ) (l : Ordered.Offers),
      let s := (barFamily N W ζ g good).sample n l
      Measurable (Function.uncurry s.price) ∧
      (∀ L, Measurable (Function.uncurry (s.capped L))) ∧
      (∀ o ω, 0 ≤ s.price o ω) ∧
      ∀ L, 0 < L → ∀ o ω,
        0 ≤ s.capped L o ω ∧ s.capped L o ω ≤ s.price o ω ∧ s.capped L o ω ≤ 4 * L ^ 2

end TetrominoDeposition.Bar
