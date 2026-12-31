/- Le Chen. V.3. Midpoints in two independent square fields. Book, Chapters 16 and 20.
Statement only. -/
module

public import TetrominoDeposition.Sh.AnchorCylinder.Section

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter

namespace TetrominoDeposition.Sh

open Graphical Shells Anchor
open Shells.Variables (Scales)

universe u

/-- The endpoint window bounds only the two sites. The comparison
is with all paths between them, with no spatial restriction. -/
def AnchorCylinder.Bands.EligibleMid (a t : ℝ) (z : ℤ) (r s : ℝ)
    (n : Counts) (p : History) : Prop :=
  AnchorCylinder.Bands.Own n (before a) (after (a+t)) s p ∧
    p.start ∈ siteWindow z r ∧ p.finish ∈ siteWindow z r

/-- Both samples use the same deterministic scale, window and thresholds.
The probability is outer probability on the product of the original laws. -/
def AnchorMidpoint : Prop :=
  ∀ (g : ℝ → ℝ) (S : Scales), Cuts.Speed.{u} g → S.Physical g →
    ∀ K δ : ℝ, 1 ≤ K → 0 < δ →
      ∃ h b : ℝ, 0 < h ∧ 0 < b ∧
        ∀ᶠ t : ℝ in atTop, ∀ a : ℝ, a+t ≤ 0 → ∀ z : ℤ,
          ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (N : Ω → Counts), Clocks P N →
            let eligible := AnchorCylinder.Bands.EligibleMid a t z (K*S.W t) (b*S.B t)
            (P.prod P).real {ω | ∃ p q, eligible (N ω.1) p ∧ eligible (N ω.2) q ∧
              |(p.site (before (a+t/2)) : ℝ) - q.site (before (a+t/2))| ≤ h*S.W t} ≤ δ

end TetrominoDeposition.Sh
