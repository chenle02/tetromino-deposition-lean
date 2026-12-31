/-
Le Chen. Separation of the central and outer observations. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleLocalTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace TetrominoDeposition.Endgame

/-- The two joint independence relations and the zero mean in E:tt-far.
The row affects the full image but none of the separated observations. -/
def TripleSeparated.{u} : Prop :=
  ∀ (b : ℕ → ℝ) (ε : ℝ) (D : ℝ≥0), 0 < ε → (∀ᶠ n : ℕ in atTop, 1 ≤ b n) →
    ∀ (α : unitInterval) (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (data : LocalData Ω)
      (ν : Gaussian.Law) [IsProbabilityMeasure ν] (row : ℕ → Ω → Offers.Row),
    data.B = b → MarkedClocks α P data.N data.A → Gaussian.Walk ν D →
    LocalBounds P data ν → (∀ᶠ n : ℕ in atTop, AEMeasurable (row n) P) →
    let r := Doubling.radius b ε
    let Λ := fun n => (P.prod ν).map (Triple.localFar data (row n) n (r n))
    Triple.Separated Λ ∧ ∀ᶠ n : ℕ in atTop, Integrable Triple.cutJ (Λ n)

end TetrominoDeposition.Endgame
