/-
Le Chen. The unused stream after testing a successful block. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.InvariantTarget
public import TetrominoDeposition.Ring.Failures

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

/-- Restrict the prefix through a successful block by any further test.
The test may specify all previous block outcomes. The suffix starts with
the next launch. The mass identity also applies when the test is null. -/
def FreshAfterBlock.{u} : Prop :=
  ∀ (L : ℕ) [NeZero L] (μ : Measure Mark) [IsProbabilityMeasure μ],
    ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (Z : S → Stream L), IID P (letterLaw L μ) Z →
      ∀ (g : Mark) (k : ℕ) (D : Set (Fin ((k+1)*(2*L)) → Letter L))
        (E : Set (Stream L)), MeasurableSet E →
          let A := {ω | Success g (Z ω) k ∧ (fun j : Fin ((k+1)*(2*L)) => Z ω j.val) ∈ D}
          P (A ∩ (later ((k+1)*(2*L)) ∘ Z) ⁻¹' E) = P A * streamLaw L μ E

end TetrominoDeposition.Ring
