module

public import TetrominoDeposition.Cell.SeparateColumn

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open scoped ENNReal

variable {ι κ : Type} {X : ι → Type}

/-- The base entry and each individual copy have identical marginal
laws. A set of values supported in any one position suffices. -/
lemma column_mass {E : Type} [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E]
    [Fintype κ] (ν : Measure E) [IsProbabilityMeasure ν]
    (base j : κ) {U V : Set (κ → E)}
    (h : (fun w => w j) ⁻¹' ((fun z => z base) '' U) ⊆ V) :
    Measure.pi (fun _ : κ => ν) U ≤ Measure.pi (fun _ : κ => ν) V := by
  let S := (fun z => z base) '' U
  have e (a : κ) :
      Measure.pi (fun _ : κ => ν) ((fun w => w a) ⁻¹' S) = ν S :=
    (measurePreserving_eval (fun _ : κ => ν) a).measure_preimage
      (Set.to_countable S).measurableSet.nullMeasurableSet
  exact le_trans (measure_mono (Set.subset_preimage_image (fun z => z base) U))
    ((e base).le.trans ((e j).ge.trans (measure_mono h)))

variable [Fintype κ] [∀ i, Fintype (X i)] [∀ i, LinearOrder (X i)]
  [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]

lemma column_step [DecidableEq ι] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (up : Bool) {A : Set (κ → Certificate X)} (hs : ∀ c ∈ A, Separate c)
    (base : κ) {s : Finset ι} {i : ι} (hi : i ∉ s) (y : Columns κ X) :
    let ν := Measure.pi (fun _ : κ => μ i)
    ν {z | update y i z ∈ matching up A base s} ≤
      ν {z | update y i z ∈ matching up A base (insert i s)} := by
  obtain ⟨j,hj⟩ := cover_column up base hs hi y
  exact column_mass (μ i) base j hj

end TetrominoDeposition.Cell
