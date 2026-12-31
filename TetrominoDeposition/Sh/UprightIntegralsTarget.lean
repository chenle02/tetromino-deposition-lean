/-
Le Chen. T:sh-order, I12a. B1 of P:sh-bar-exchange. Book, Chapter 20. Statement only.
-/
module

public import TetrominoDeposition.Sh.UprightFamilyTarget
public import TetrominoDeposition.Bar.PriceAtTarget

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright

open Graphical (Counts Time Clocks)

universe u

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The full, uncapped price in physical clock time r. The singleton
has offer zero. The deterministic left offers are in book units. -/
def xj (P : Measure Ω) (N : Ω → Counts) (H : Time)
    (A : Finset ℤ) (hA : A.Nonempty) (f : ℤ → ℝ) (j : ℤ) : ℝ :=
  let l := Gaussian.FlatSide.experiment A hA f j
  ∫ r in Ioc (0 : ℝ) (H : ℝ), ∫ ω, ∑' z : ℤ,
    (cutData (N ω) r.toNNReal H l).X z ∂P

/-- Use exactly the same flat field as AllowedPrice at any horizon. -/
def flatGap (N : Ω → Counts) (H : Time) (A : Finset ℤ) (hA : A.Nonempty)
    (f : ℤ → ℝ) (j : ℤ) (ω : Ω) : ℝ :=
  let S := fun i => Cell.scoreFromZero N (fun _ => Bar.edgeMarks) .output 0 i H ω / 4
  Gaussian.offered A hA f S - S j

/-- I8d takes this identity at each successive j. Only strict ordering
of the two classes is required. The same f is used in both gaps. -/
def IntegratedPrice : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ H : Time, 0 < H →
    ∀ (A : Finset ℤ) (hA : A.Nonempty) (f : ℤ → ℝ) (j : ℤ), (∀ i ∈ A, i < j) →
      0 ≤ xj P N H A hA f j ∧
      2 * xj P N H A hA f j =
        (∫ ω, (flatGap N H A hA f (j+1) ω)^2 ∂P) -
          ∫ ω, (flatGap N H A hA f j ω)^2 ∂P

/-- A cut is specified by age and site. The remaining clock time is
the horizon minus the age. -/
def priceCut (N : Ω → Counts) (H : Time) (l : Ordered.Offers) (o : Exchange.Cut) (ω : Ω) : ℝ :=
  (cutData (N ω) ((H : ℝ) - o.1).toNNReal H l).X o.2

/-- Both representations of x are finite integrals. The product law
in age and site is the cut measure of the normalized family. -/
def PriceMass : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ H : Time, 0 < H →
    ∀ (A : Finset ℤ) (hA : A.Nonempty) (f : ℤ → ℝ) (j : ℤ), (∀ i ∈ A, i < j) →
      let l := Gaussian.FlatSide.experiment A hA f j
      let ν := Exchange.cuts 1 (H : ℝ)
      let μ := (volume.restrict (Ioc (0 : ℝ) (H : ℝ))).prod P
      let X := fun (w : ℝ × Ω) z => (cutData (N w.2) w.1.toNNReal H l).X z
      Integrable (fun ω => (flatGap N H A hA f j ω)^2) P ∧
      Integrable (fun ω => (flatGap N H A hA f (j+1) ω)^2) P ∧
      (∀ᵐ w ∂μ, Summable (X w)) ∧ Integrable (fun w => ∑' z, X w z) μ ∧
      Integrable (Function.uncurry (priceCut N H l)) (ν.prod P) ∧
      xj P N H A hA f j = ∫ o, ∫ ω, priceCut N H l o ω ∂P ∂ν

/-- Y is a count of two rightmost meeting indicators. Scale the offers
before calling the port and leave the count unchanged. -/
def meetingCut (N : Ω → Counts) (H : Time) (l : Ordered.Offers)
    (o : Exchange.Cut) (ω : Ω) : ℝ :=
  Bar.meetCount (N ω) H H (uprightOffers l) o

def IntegratedMeeting : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ H : Time, 0 < H →
    ∀ l : Ordered.Offers, (∀ k, l.site k < l.j) →
      let ν := Exchange.cuts 1 (H : ℝ)
      let E := {ω | Bar.MeetBy (N ω) Bar.edgeMarks H H (uprightOffers l)}
      NullMeasurableSet E P ∧ Integrable (Function.uncurry (meetingCut N H l)) (ν.prod P) ∧
        (∫ o, ∫ ω, meetingCut N H l o ω ∂P ∂ν) = P.real E

end TetrominoDeposition.Sh.Upright

namespace TetrominoDeposition.Sh

/-- B1 at every positive horizon. The uniform telescoped estimate is
an I8d consumer of price. No asymptotic horizon assumption enters here. -/
structure UprightIntegrals.{u} : Prop where
  price : Bar.BarPriceAt.{u} → Upright.PriceUnits → Upright.IntegratedPrice.{u}
  mass : Bar.BarPriceAt.{u} → Upright.PriceUnits → Upright.PriceMass.{u}
  meeting : Upright.IntegratedMeeting.{u}

end TetrominoDeposition.Sh
