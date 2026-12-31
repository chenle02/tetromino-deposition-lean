/-
Le Chen. The four walk endpoint moments in L:tt-double. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleAssemblyTarget

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped NNReal

namespace TetrominoDeposition.Endgame

/-- At every common radius the four walk coordinates on the raw samples
have moments at scale √r. The walk laws need hold only eventually. -/
def TripleEndpoints : Prop :=
  ∀ (D : ℝ≥0) (r : ℕ → ℕ)
    (ν : Gaussian.Law) [IsProbabilityMeasure ν]
    (M : ℕ → Measure Triple.MiddleSample) [∀ n, IsProbabilityMeasure (M n)]
    (F : ℕ → Measure Triple.FreshSample) [∀ n, IsProbabilityMeasure (F n)],
    let ω := fun n => (M n).map (Triple.readMiddle (r n))
    let ω' := fun n => (F n).map (Triple.readFresh (r n))
    Gaussian.Walk ν D →
    (∀ᶠ n : ℕ in atTop, (M n).map (fun s => s.2.1) = ν ∧ (F n).map (fun s => s.2.1) = ν) →
    Triple.Endpoints ω ω' r

end TetrominoDeposition.Endgame
