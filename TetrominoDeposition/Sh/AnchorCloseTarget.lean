/- Le Chen. V.3. Close disjoint paths in one square clock field. Book, Chapters 16 and 20.
Statement only. -/
module

public import TetrominoDeposition.Sh.AnchorMidpointTarget
public import TetrominoDeposition.Sh.AnchorInverseTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter
open scoped ENNReal

namespace TetrominoDeposition.Sh

open Graphical Shells Anchor
open Shells.Variables (Scales)

universe u

/-- Only the starts are localized. Both paths pay one per decision.
The common distance is chosen before the duration, centre and realization. -/
def AnchorClose : Prop :=
  ∀ (g : ℝ → ℝ) (S : Scales), Cuts.Speed.{u} g → S.Physical g →
    ∀ K δ w : ℝ, 1 ≤ K → 0 < δ → 0 < w →
      ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ w ∧
        ∀ᶠ T : ℝ in atTop, ∀ a : ℝ, a+T ≤ 0 → ∀ z : ℤ,
          ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (N : Ω → Counts), Clocks P N →
            ∃ E : Set Ω, MeasurableSet E ∧ P E ≤ ENNReal.ofReal δ ∧
              ∀ ω ∉ E, good (N ω) → ∀ p q : History,
                (path (N ω) (before a) (after (a+T)) p ∧ p.start ∈ siteWindow z (K*S.W T) ∧
                  Refill.cost (g 0) p ≤ K*S.B T) →
                (path (N ω) (before a) (after (a+T)) q ∧ q.start ∈ siteWindow z (K*S.W T) ∧
                  Refill.cost (g 0) q ≤ K*S.B T) →
                p.Close q none (ρ*S.W T) → ¬ p.Apart q none

/-- Q10 supplies the fixed penalties. The independent midpoint bound
leaves the panel count and the disjoint certificate comparison to prove. -/
def AnchorCloseFromInputs : Prop :=
  AnchorInverseScale.{u} → AnchorMidpoint.{u} → AnchorClose.{u}

end TetrominoDeposition.Sh
