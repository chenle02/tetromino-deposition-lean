/-
Le Chen. The number of cuts that can carry weight. Book, Chapter 16 (L:tt-cuts and
E:tt-count-tails). Statement only.
-/
module

public import TetrominoDeposition.Exchange.PriceSampleDefs
public import TetrominoDeposition.Shells.Variables.Target
public import TetrominoDeposition.Shells.Diameter.Intervals
public import TetrominoDeposition.Shells.Count.Bound

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Exchange

open Graphical (Counts)
open Shells
open Shells.Variables (Scales)

/-- X03 from the ordinary intervals (H09), the shell variables S1 (H13) and
the count of meetings S7 (H14), on one law of the clocks. The family is the
physical one, so the lists have C₀ = 4 and c₀ = 1/4 in E:tt-lists. -/
def CutsSupply.{u} : Prop :=
  ∀ (α : unitInterval), 0 < α →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Cell.Bits), MarkedClocks α P N B →
      let h := Cell.stored N B
      let f := Prod.map h h
      let Q := P.map h
      let v := Cell.velocity P N (Cell.marks ∘ B)
      ∀ S : Scales, S.Physical v →
        Diameter.Ordinary (P.prod P) f S (v 0) →
        (∀ d e p : ℝ, 0 < d → d < e → e < p → Variables.Conclusion P h S (v 0) d e p) →
        Count.Estimate.{u} (P.prod P) f (Q.prod Q) S (v 0) →
        ∀ (ζ g η : ℝ) (good : Set Ω), 0 < ζ → ζ < 1/2 →
          0 < η → η ≤ S.a → η ≤ 1 - 2*S.b → 0 ≤ g → g ≤ η/4 → GoodSet P N B ζ good →
          let F := priceFamily N B α (fun n => S.W n) ζ g good
          F.SizeTails P ∧ F.CountMoments P ∧ F.EarlyCount P η

end TetrominoDeposition.Exchange
