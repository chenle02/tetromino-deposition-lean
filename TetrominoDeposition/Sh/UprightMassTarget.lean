/-
Le Chen. T:sh-order, I12d. B4 of P:sh-bar-exchange. Book, Chapter 20. Adapts
Sh.Cuts.MassBound to the two bar vacancies and the normalized family. Statement only.
-/
module

public import TetrominoDeposition.Sh.UprightCutCountTarget
public import TetrominoDeposition.Sh.UprightGradientsTarget
public import TetrominoDeposition.Sh.UprightIntegralsTarget
public import TetrominoDeposition.Sh.UprightMeetingsTarget

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Upright.Cuts

open Graphical (Counts Clocks)
open Exchange (Cut cuts)
open Shells.Variables (Scales)

universe u

namespace Data

variable (d : Data)

/-- The cut is indexed by age. Its two contributions use one sample. -/
def weight (m : Counts) (o : Cut) : ℝ :=
  let w := d.atCut m o
  w.data.X o.2 + w.Y

def mass (m : Counts) (U : Set Cut) : ℝ :=
  ∫ o in U, d.weight m o ∂cuts 1 d.H

def removed (m : Counts) (L : ℝ) (o : Cut) : ℝ :=
  let w := d.atCut m o
  w.data.X o.2 - w.data.XL o.2 L

def loss (m : Counts) (L : ℝ) : ℝ :=
  ∫ o, d.removed m L o ∂cuts 1 d.H

def y {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Counts) : ℝ :=
  ∫ o, ∫ ω, meetingCut N d.H d.list o ω ∂P ∂cuts 1 d.H

def LateRegime (S : Scales) (ζ : ℝ) : Prop :=
  (d.H : ℝ) = d.n ^ (1 + ζ) ∧ d.a ≤ eta S * ζ / 8

/-- Both winners meet and every late cut free of rings has zero weight. -/
def LateSuccess (m : Counts) : Prop :=
  Bar.MeetBy m Bar.edgeMarks d.H d.H (uprightOffers d.list) ∧
    ∀ o : Cut, (d.H : ℝ)/2 ≤ o.1 → (d.atCut m o).Quiet → d.weight m o = 0

end Data

def NormBound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → ℝ) (p K : ℝ) : Prop :=
  MemLp Z (ENNReal.ofReal p) P ∧ lpNorm Z (ENNReal.ofReal p) P ≤ K

/-- The size threshold and constant precede the gap exponent, horizon,
list, offers and realization of the rate-one clocks. -/
def OnRange (S : Scales) (C₀ c₀ : ℝ)
    (F : ℝ → (Ω : Type u) → [MeasurableSpace Ω] → Measure Ω → (Ω → Counts) → Data → Prop) :
    Prop :=
  ∃ C n₀ : ℝ, 0 < C ∧ 1 ≤ n₀ ∧
    ∀ d : Data, n₀ ≤ d.n → d.Allowed S C₀ c₀ →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → F C Ω P N d

/-- One power for the simultaneous event and the expected meeting
weight. The p-norm has exponent divided by p. -/
def Late (S : Scales) (C₀ c₀ : ℝ) : Prop :=
  ∀ ζ : ℝ, ζ ∈ Ioo (0 : ℝ) (1/2) → ∃ δ : ℝ, 0 < δ ∧
    (OnRange.{u} S C₀ c₀ fun C _ _ P N d => d.LateRegime S ζ →
      P.real {ω | ¬ d.LateSuccess (N ω)} ≤ C * d.n ^ (-δ) ∧
      d.y P N ∈ Icc (1 - C * d.n ^ (-δ)) 1) ∧
    ∀ p : ℝ, 1 ≤ p → OnRange.{u} S C₀ c₀ fun C _ _ P N d => d.LateRegime S ζ →
      NormBound P (fun ω => d.mass (N ω) {o | (d.H : ℝ)/2 ≤ o.1}) p (C * d.n ^ (-δ/p))

/-- The exponent P₅ comes from the simultaneous B3 gradient event.
The cap threshold precedes p and the requested error power. -/
structure MassBound (S : Scales) (C₀ c₀ P₅ : ℝ) : Prop where
  total : ∀ p ε : ℝ, 1 ≤ p → 0 < ε → OnRange.{u} S C₀ c₀ fun C _ _ P N d =>
    (∀ᵐ ω ∂P, Integrable (d.weight (N ω)) (cuts 1 d.H)) ∧
    NormBound P (fun ω => d.mass (N ω) univ) p (C * d.n ^ ε)
  early : ∀ p ε J : ℝ, 1 ≤ p → 0 < ε → 0 < J → OnRange.{u} S C₀ c₀ fun C _ _ P N d =>
    d.a ≤ eta S * ε / 2 →
      NormBound P (fun ω => d.mass (N ω) {o | o.1 ≤ d.n ^ (1-ε)}) p (C * d.n ^ (-J))
  truncate : ∃ b₀ : ℝ, P₅ < b₀ ∧ ∀ p J : ℝ, 1 ≤ p → 0 < J →
    OnRange.{u} S C₀ c₀ fun C _ _ P N d => ∀ L : ℝ, Real.log (2+d.n) ^ b₀ ≤ L →
      (∀ᵐ ω ∂P, Integrable (d.removed (N ω) L) (cuts 1 d.H)) ∧
      NormBound P (fun ω => d.loss (N ω) L) p (C * d.n ^ (-J))
  late : Late.{u} S C₀ c₀

/-- The counted, witnessed and late cuts all use the same normalized
family and the same full-measure set. The cap is in book units. -/
def FamilyMass (S : Scales) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ (ζ a : ℝ) (G : Set Ω),
    ζ ∈ Ioo (0 : ℝ) (1/2) → a ∈ Icc (0 : ℝ) (eta S / 4) → a ≤ eta S * ζ / 8 →
    Exchange.GoodSet P N (fun _ _ => true) ζ G →
    let F := uprightFamily N S.B ζ a G
    F.CommonSite P ∧ ∀ C₅ P₅ b₀ : ℝ, 1 ≤ C₅ → 0 < P₅ → P₅ < b₀ →
      GradientBound.{u} S 4 (1/4) C₅ P₅ → F.Times P b₀ (eta S)

end TetrominoDeposition.Sh.Upright.Cuts

namespace TetrominoDeposition.Sh

open Shells.Variables Upright.Cuts

structure UprightMass.{u} : Prop where
  bounds : UprightPaths.{u} → Upright.PriceUnits → Upright.IntegratedMeeting.{u} →
    Upright.Witness.Strict → Upright.Witness.PriceCap →
    ∀ (S : Scales) (g : ℝ → ℝ), S.Physical g → Upright.Trace.Common.{u} S →
    Upright.Cuts.Readers → SizeTails.{u} S → Sharp.{u} S → Early.{u} S →
    ∀ C₀ c₀ C₅ P₅ : ℝ, 2 ≤ C₀ → 0 < c₀ → 1 ≤ C₅ → 0 < P₅ →
    GradientBound.{u} S C₀ c₀ C₅ P₅ → MassBound.{u} S C₀ c₀ P₅
  family : Upright.PriceUnits → Upright.FamilyLaws.{u} →
    ∀ S : Scales, 0 < eta S → FamilyEarly.{u} S → FamilyCount.{u} S →
      FamilyWitness.{u} S → Late.{u} S 4 (1/4) → FamilyMass.{u} S

end TetrominoDeposition.Sh
