/-
Le Chen. Splitting the remaining clocks on one window. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ArcGain.Target

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ring

open Graphical Lift ArcGain TwoChances ExteriorModel

/-- 4L · SplitRest. With the arcs split, splitting the remaining
clocks does not lower the mean. Both priced maxima are integrable
for arbitrary real end prices. -/
def SplitRest.{u} : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (K : Ω → Cell.Bits), MarkedClocks α P N K →
      ∀ (L : ℕ) [NeZero L], 6 ≤ L → ∀ r : Time,
        let D := fun ω => launches L r (N ω) (K ω)
        let pw := fun (q : Ω × Ω) =>
          paired (D q.1) r (N q.2) (bitsOf true) (rowsFor (2*L) true (K q.2))
        ∀ f g : Surface (2*L),
          Integrable (fun q => top f g (pw q)) (P.prod P) ∧
          Integrable (fun ω => top f g (word (2*L) (N ω) (K ω) r)) P ∧
          ∫ q, top f g (pw q) ∂(P.prod P) ≤ ∫ ω, top f g (word (2*L) (N ω) (K ω) r) ∂P

end TetrominoDeposition.Ring
