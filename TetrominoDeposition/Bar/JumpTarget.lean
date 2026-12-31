/-
Le Chen. The jumps of the base total of the upright bar at the rings, and the price identity
at one fixed price. Statements only. EDGE-FIRST ONLY, as in T:sh-order. Book, Chapter 20
(E:sh-bar-I) for the model, for the formula at a fixed price. One-cell versions, in
Exchange/PriceIdentity: `gBase_telescope` (Telescope.lean), `ringJump_insert`
(InsertJump.lean), `jump_mean` (JumpMean.lean), `Dval` (MeckeJump.lean), `PriceCutIdentity`
(CoreFromCut.lean). The prices with a tie, `tiePrices l`, are countable and the same for all
clocks.
-/
module

public import TetrominoDeposition.Bar.RingTarget
public import TetrominoDeposition.Bar.BaseTarget
public import TetrominoDeposition.Bar.MeetingTarget

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Bar

open Graphical Cell
open Ages.Insert (addRing)
open Exchange.PriceIdentity (tiePrices)

universe u

/-- The base total at a ring of `a` at time `v`, minus its value just before. -/
def ringJump (n : Counts) (v hor : Time) (l : Ordered.Offers) (bp : ℝ) (a : ℤ) : ℝ :=
  baseVal n edgeMarks v hor l bp - WithBot.unbotD 0
    (firstBot a (fArr n edgeMarks v hor l bp) (hOpen n v) (labAt n edgeMarks v hor l bp))

/-- At a cut `r` without a ring: the total with the shift first, minus the total with the launch
at `a` first. -/
def jumpAt (n : Counts) (r hor : Time) (l : Ordered.Offers) (bp : ℝ) (a : ℤ) : ℝ :=
  let F := fArr n edgeMarks r hor l bp
  let lab := labAt n edgeMarks r hor l bp
  WithBot.unbotD 0 (lastBot a F (hMax n edgeMarks r) lab) -
    WithBot.unbotD 0 (firstBot a F (hMax n edgeMarks r) lab)

/-- The change of the base total over the horizon is the sum of its jumps at the rings, and only
finitely many of them are not zero. -/
def JumpTelescope : Prop :=
  ∀ n : Counts, good n → ∀ (hor : Time) (l : Ordered.Offers), ∀ bp ∉ tiePrices l,
    ∃ R : Finset (ℤ × Time), (∀ p ∈ R, p.2 ≤ hor ∧ ring n p.1 p.2) ∧
      (∀ (a : ℤ) (v : Time), v ≤ hor → ring n a v → (a, v) ∉ R → ringJump n v hor l bp a = 0) ∧
      baseChange n hor l bp = ∑ p ∈ R, ringJump n p.2 hor l bp p.1

/-- The jump at an added ring is read from the clocks without it. -/
def JumpInsert : Prop :=
  ∀ n : Counts, good n → ∀ r hor : Time, 0 < r → r ≤ hor → (∀ y : ℤ, ¬ ring n y r) →
    ∀ (l : Ordered.Offers) (bp : ℝ) (a : ℤ),
      ringJump (addRing a r n) r hor l bp a = jumpAt n r hor l bp a

/-- The absolute jumps, summed over the sites, have a finite mean, with one bound for all cuts
and prices. -/
def JumpMean : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts),
    Clocks P N → ∀ (hor : Time) (l : Ordered.Offers), ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (bp : ℝ) (r : Time), r ≤ hor →
        ∫⁻ ω, (∑' a : ℤ, ENNReal.ofReal |jumpAt (N ω) r hor l bp a|) ∂P ≤ C

/-- On good clocks the jump is read by one measurable function of the clocks and the time. -/
def JumpTest : Prop :=
  ∀ (hor : Time) (l : Ordered.Offers) (bp : ℝ) (a : ℤ), ∃ D : Counts × Time → ℝ, Measurable D ∧
    ∀ n : Counts, good n → ∀ v : Time, 0 < v → v ≤ hor → D (n, v) = ringJump n v hor l bp a

/-- At almost every price the mean change of the base total is not negative, and it is the
integral of the density of the price over the cuts. -/
def BarCutIdentity : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (ζ : ℝ) (good : Set Ω),
    Clocks P N → Exchange.GoodSet P N (fun _ _ => true) ζ good →
    ∀ n : ℕ, 0 < n → ∀ l : Ordered.Offers, (∀ k : Fin l.size, l.site k < l.j) →
      let H : ℝ := (n : ℝ) ^ (1 + ζ)
      ∀ᵐ bp : ℝ, 0 ≤ ∫ ω, baseChange (N ω) H.toNNReal l bp ∂P ∧
        ∫⁻ o, ∫⁻ ω, barDens N good H l ((o, ω), bp) ∂P ∂Exchange.cuts 1 H =
          ENNReal.ofReal (∫ ω, baseChange (N ω) H.toNNReal l bp ∂P)

end TetrominoDeposition.Bar
