/-
Le Chen. Expected priced maximum under a split of any set of pairs. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ArcGain.Target
public import TetrominoDeposition.Ring.SplittingTarget

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ring

open Graphical

/-- The expectation form of RingSplitting, without a visit restriction.
The two prices are arbitrary real functions on the finite ring. -/
def SplitMean.{u} : Prop :=
  ∀ (L : ℕ) [NeZero L] (μ : Measure Mark) [IsProbabilityMeasure μ] (T : Time)
    (A : Set (ZMod (2*L))) (D : List (Background (2*L))), fixedOutside A T D →
      permitted L μ D none → ∀ (f g : Surface (2*L)) (θ η : unitInterval), θ ≤ η →
      ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
        (N : S → Counts) (B : S → Cell.Bits) (U : S → JarRows (2*L)),
          SplitInputs θ μ P N B U →
      ∀ (S' : Type u) [MeasurableSpace S'] (Q : Measure S') [IsProbabilityMeasure Q]
        (N' : S' → Counts) (B' : S' → Cell.Bits) (U' : S' → JarRows (2*L)),
          SplitInputs η μ Q N' B' U' →
        let Y := fun n b u => ArcGain.top f g (pairedWord A T D n b u)
        let X := fun ω => Y (N ω) (B ω) (U ω)
        let X' := fun ω => Y (N' ω) (B' ω) (U' ω)
        Measurable X ∧ Integrable X P ∧ Measurable X' ∧ Integrable X' Q ∧
          (∫ ω, X ω ∂P) ≤ ∫ ω, X' ω ∂Q

end TetrominoDeposition.Ring
