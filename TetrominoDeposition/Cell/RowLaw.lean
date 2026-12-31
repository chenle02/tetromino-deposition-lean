module

public import TetrominoDeposition.Cell.CertificateRows

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open scoped ENNReal

variable {ι κ : Type} {X : ι → Type}

variable [Fintype ι] [Fintype κ] [∀ i, MeasurableSpace (X i)]

def columnLaw (κ : Type) [Fintype κ] (μ : ∀ i, Measure (X i)) : Measure (Columns κ X) :=
  Measure.pi (fun i => Measure.pi (fun _ : κ => μ i))

variable (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]

lemma base_law (base : κ) :
    MeasurePreserving (fun y : Columns κ X => fun i => y i base)
      (columnLaw κ μ) (Measure.pi μ) :=
  measurePreserving_pi (fun i => Measure.pi (fun _ : κ => μ i)) μ
    (f := fun i (y : κ → X i) => y base)
    (fun i => measurePreserving_eval (fun _ : κ => μ i) base)

def transposeRows (y : Columns κ X) (j : κ) (i : ι) := y i j

lemma rows_law [∀ i, Fintype (X i)] [∀ i, MeasurableSingletonClass (X i)] :
    MeasurePreserving (transposeRows (κ := κ) (X := X))
      (columnLaw κ μ) (Measure.pi fun _ : κ => Measure.pi μ) := by
  have m : Measurable (transposeRows (κ := κ) (X := X)) := measurable_of_countable _
  refine ⟨m,Measure.ext_of_singleton fun y => ?_⟩
  have hp : transposeRows ⁻¹' {y} = ({fun i j => y j i} : Set (Columns κ X)) := by
    ext z
    simp only [Set.mem_preimage,Set.mem_singleton_iff,funext_iff,transposeRows]
    exact forall_comm
  rw [Measure.map_apply m (measurableSet_singleton _), hp, columnLaw]
  simp only [Measure.pi_singleton]
  exact Finset.prod_comm

end TetrominoDeposition.Cell
