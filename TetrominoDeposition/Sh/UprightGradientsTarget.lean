/-
Le Chen. T:sh-order, I12c. Simultaneous gradients and the normalized family at positive
cuts in P:sh-bar-exchange B3. Book, Chapter 20. The layer control adapts Sh.CutMassTarget to
normalized upright scores. Statement only.
-/
module

public import TetrominoDeposition.Sh.UprightEarlyTarget
public import TetrominoDeposition.Sh.UprightWitnessTarget

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright.Cuts

open Graphical (Counts Clocks good)
open Shells
open Shells.Variables (Scales)
open Anchor (pre post Span)

universe u

namespace Data

variable (d : Data)

def atCut (m : Counts) (o : Exchange.Cut) : Witness.Datum :=
  ⟨m, d.H, d.list, o⟩

/-- One attained continuation value per site. The reach and gradient
tests use the very same layer, before or after any decision. -/
def Control (m : Counts) (K R : ℝ) : Prop :=
  ∀ c, Span (pre d.H) c → Span c (post 0) →
    (∀ p, path m (pre d.H) c p → d.starts p.start → |(p.finish : ℝ)| ≤ K) ∧
    ∃ F : ℤ → ℝ,
      (∀ i, IsGreatest {s | ∃ p, path m c (post 0) p ∧ p.start = i ∧ s = pay p} (F i)) ∧
      ∀ i j : ℤ, |(i : ℝ)| ≤ K + 5 → |i - j| ≤ 3 → |F i - F j| ≤ R

/-- Count the very same integer pair at all large port thresholds,
with physical offers and slack. The ordinary paths use book units. -/
def Evidence (m : Counts) (o : Exchange.Cut) (R D₀ : ℝ) : Prop :=
  let w := d.atCut m o
  (w.data.prices o.2).Nonempty ∧
    w.data.X o.2 ≤ 16 * (4 + R)^2 ∧ w.Y ≤ 2 ∧
    (∃ p q, w.Through true (5*R+5) p ∧ w.Through false (5*R+5) q ∧
      (p.restrict (pre d.H) (pre w.r)).Apart (q.restrict (pre d.H) (pre w.r)) none) ∧
    (∀ L : ℝ, 5*R+5 ≤ L → w.data.XL o.2 L = w.data.X o.2) ∧
    ∀ D : ℝ, D₀ ≤ D →
      Bar.countedAt m d.H d.H (uprightOffers d.list) D ⌊o.1⌋ o.2

def Simultaneous (m : Counts) (C₅ P₅ D₀ : ℝ) : Prop :=
  let K := C₅ * (d.H : ℝ)
  let R := Real.log (2+d.n) ^ P₅
  d.Control m K R ∧ ∀ o,
    let w := d.atCut m o
    w.Quiet → w.Bounds K R ∧ (w.Positive → d.Evidence m o R D₀)

end Data

/-- The clock event and threshold D₀ do not depend on the polynomial
order of the error. Its constant and size threshold may use that order. -/
def GradientBound (S : Scales) (C₀ c₀ C₅ P₅ : ℝ) : Prop :=
  ∃ (D₀ : ℝ) (G : Data → Set Counts), 1 ≤ D₀ ∧
    (∀ d, MeasurableSet (G d) ∧ (d.Allowed S C₀ c₀ →
      ∀ m, good m → m ∈ G d → d.Simultaneous m C₅ P₅ D₀)) ∧
    ∀ J : ℝ, 0 < J → ∃ C n₀ : ℝ, 0 < C ∧ 1 ≤ n₀ ∧
    ∀ d : Data, n₀ ≤ d.n → d.Allowed S C₀ c₀ →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
      P.real {ω | N ω ∉ G d} ≤ C * d.n ^ (-J)

def Gradients (S : Scales) : Prop :=
  ∀ C₀ c₀ : ℝ, 2 ≤ C₀ → 0 < c₀ → ∃ Cmin : ℝ, 1 ≤ Cmin ∧
    ∀ C₅ : ℝ, Cmin ≤ C₅ → ∃ P₅ : ℝ, 0 < P₅ ∧ GradientBound.{u} S C₀ c₀ C₅ P₅

/-- Ordered.Offers.allowed uses C₀ = 4 and c₀ = 1/4. The cap with
port depth needs no exceptional event. Keep the same P₅ for Witness. -/
def FamilyWitness (S : Scales) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ (ζ a : ℝ) (G : Set Ω),
    ζ ∈ Ioo (0 : ℝ) (1/2) → a ∈ Icc (0 : ℝ) (eta S / 4) →
    Exchange.GoodSet P N (fun _ _ => true) ζ G →
    let F := uprightFamily N S.B ζ a G
    F.PriceCap P ∧ ∀ C₅ P₅ : ℝ, 1 ≤ C₅ → 0 < P₅ →
      GradientBound.{u} S 4 (1/4) C₅ P₅ → F.Witness P P₅

end TetrominoDeposition.Sh.Upright.Cuts

namespace TetrominoDeposition.Sh

open Shells.Variables Upright.Cuts

/-- B3 on the full B2 range, followed by the two X04 projections. -/
structure UprightGradients.{u} : Prop where
  simultaneous : UprightPaths.{u} → Upright.Witness.Strict → Upright.Witness.PriceCap →
    Upright.Witness.Paths → ∀ (S : Scales) (g : ℝ → ℝ), S.Physical g →
    Upright.Intervals.{u} S (g 0) → SizeTails.{u} S → Gradients.{u} S
  family : Upright.PriceUnits → Upright.Witness.PriceCap →
    ∀ S : Scales, FamilyWitness.{u} S

end TetrominoDeposition.Sh
