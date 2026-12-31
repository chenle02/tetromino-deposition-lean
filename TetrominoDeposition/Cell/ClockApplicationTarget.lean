/-
Le Chen. The stopped change of retention applied to marked clocks. For Chapter 13. Different
finite-box experiment, with its own constants.
-/
module

public import TetrominoDeposition.Cell.ChronologyTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention

/-- Count the eligible candidates under the ordinary allocation.
Both the retained and the discarded candidates are tested. -/
def ordinaryCost (u : ℝ) (r T : Time) (p : ParentHistory) (J : List Slot)
    (x : TrialField) : ℝ :=
  eligibleCount u r T p J (keepMask x)

def accelerated (δ : unitInterval) (u : ℝ) (r T : Time) (p : ParentHistory)
    (J : List Slot) (x : TrialField) : ParentHistory :=
  maskedHistory p (changedMask δ u r T p J x) true

/-- Apply the finite comparison, with no representation or cost
assumption. All times are physical. The estimates concern finite
boxes of any size, without passing to a density on the whole line. -/
def ClockApplication.{v} : Prop :=
  ChronologicalTrials ∧
  ∀ (Λ : Finset ℤ) (r T : Time), r ≤ T →
  ∀ (u : ℝ) (α β δ : unitInterval)
    (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (B R : Ω → Bits), MarkedClocks α P N B → Priorities β P N B R →
    let H := fun ω => ((N ω,B ω),R ω)
    let Q := P.prod (fieldLaw δ)
    let J := fun ω => readBox Λ r T (N ω)
    let C := fun z : Ω × TrialField => ordinaryCost u r T (H z.1) (J z.1) z.2
    let S := fun z : Ω × TrialField => boxStop δ u r T (H z.1) (J z.1) z.2
    let A := fun z : Ω × TrialField => accelerated δ u r T (H z.1) (J z.1) z.2
    let k := (T:ℝ) - (r:ℝ)
    Integrable C Q ∧ (∫ z, C z ∂Q) ≤ 6*k ∧
    Integrable S Q ∧ (∫ z, S z ∂Q) ≤ 96*(δ:ℝ)^2*k ∧
    AEMeasurable A Q ∧
    ∀ (m : ℝ) (F : ParentHistory → ℝ), Measurable F → (∀ p, 0 ≤ F p ∧ F p ≤ m) →
      Integrable (F ∘ A) Q ∧ (∫ z, F (A z) ∂Q) ≤ 4 * (∫ ω, F (H ω) ∂P)

end TetrominoDeposition.Cell
