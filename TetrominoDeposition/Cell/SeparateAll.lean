module

public import TetrominoDeposition.Cell.ColumnIntegral
public import TetrominoDeposition.Cell.RowLaw

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open scoped ENNReal

variable {ι κ : Type} {X : ι → Type}
variable [Fintype ι] [Fintype κ] [∀ i, Fintype (X i)]
  [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
  (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
  [∀ i, LinearOrder (X i)] (up : Bool) {A : Set (κ → Certificate X)}

lemma all_columns [DecidableEq ι] (hs : ∀ c ∈ A, Separate c) (base : κ)
    (s : Finset ι) :
    columnLaw κ μ (matching up A base ∅) ≤ columnLaw κ μ (matching up A base s) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact le_rfl
  | @insert i s hi ih =>
    exact ih.trans (section_le (fun l => Measure.pi (fun _ : κ => μ l)) i
      (column_step μ up hs base hi))

lemma use_base (hs : ∀ c ∈ A, Separate c) (base : κ) :
    Measure.pi μ {x | Succeeds up A (fun _ => x)} ≤
      (Measure.pi (fun _ : κ => Measure.pi μ)) {y | Succeeds up A y} := by
  classical
  rw [← (base_law μ base).measure_preimage
        (Set.to_countable _).measurableSet.nullMeasurableSet,
      ← (rows_law μ).measure_preimage
        (Set.to_countable _).measurableSet.nullMeasurableSet]
  have e (y : Columns κ X) : readRows base ∅ y = fun _ i => y i base := by
    funext j i
    simp [readRows]
  have f (y : Columns κ X) : readRows base Finset.univ y = transposeRows y := by
    funext j i
    simp [readRows,transposeRows]
  simpa only [matching,e,f,preimage,mem_ofPred_eq] using
    all_columns μ up hs base Finset.univ

end TetrominoDeposition.Cell
