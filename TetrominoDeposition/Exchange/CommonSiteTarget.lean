/-
Le Chen. No weight at late cuts, and the meeting of the two winners. Book, Chapter 16,
from P:tt-common and P:tt-witness. Statement only.
-/
module

public import TetrominoDeposition.Exchange.WitnessTarget
public import TetrominoDeposition.Shells.Selected.Common
public import TetrominoDeposition.Cell.FilmSpeed

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Exchange

open Graphical (Counts)
open Shells
open Shells.Variables (Scales)

/-- X05 part two, from the common site (H13) and the paths at a cut with
weight (X04). The common site is the output of H13 on one clock space, that of
films, where each point is a regular path. The price family reads the axis before
time zero and `Common` after it. The shift acts on films and preserves their
law, so one bound serves all horizons. The gap has the bound of P:tt-time. -/
def CommonSiteSupply.{u} : Prop :=
  ∀ (α : unitInterval), 0 < α →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Cell.Bits), MarkedClocks α P N B →
      let h := Cell.stored Cell.Chord.frames Cell.Chord.flags
      let v := Cell.velocity P N (Cell.marks ∘ B)
      ∀ S : Scales, S.Physical v →
        (∀ (ρ : Measure Cell.Chord.Film) [IsProbabilityMeasure ρ],
          MarkedClocks α ρ Cell.Chord.frames Cell.Chord.flags →
          Selected.Common (ρ.prod ρ) (Prod.map h h) S) →
        ∀ (b ζ g η : ℝ) (good : Set Ω), 0 < b → 0 < ζ → ζ < 1/2 →
          0 < η → η ≤ S.a → η ≤ 1 - 2*S.b → 0 ≤ g → g ≤ η/4 → g ≤ η*ζ/8 →
          GoodSet P N B ζ good →
          let F := priceFamily N B α (fun n => S.W n) ζ g good
          (∀ J : ℝ, 0 < J → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
            ∀ l : Ordered.Offers, l.allowed n (F.W n) F.g →
              P {ω | ¬ ∀ᵐ o ∂F.ν n, 0 < (F.sample n l).weight o ω →
                PathsAt (N ω) (B ω) (F.N n) l o (5 * Real.log (2+n) ^ b + 5)} ≤
                ENNReal.ofReal (K * (n : ℝ) ^ (-J))) →
          F.CommonSite P

end TetrominoDeposition.Exchange
