/-
Le Chen. The cost of reaching other intervals and upper deviations on the line. Book, Chapter
4.
-/
module

public import TetrominoDeposition.Cell.CutRecord

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {side : EndFixed} {u v η δ θ : ℝ} {b T : ℕ}

variable [IsProbabilityMeasure μ]

lemma split_records (h : Inputs μ P N B) (a : Time) :
    let r := sampleRecord N B
    IndepFun (pastRecord a ∘ r) (nextRecord a ∘ r) P ∧
    IdentDistrib (nextRecord a ∘ r) r P P := by
  obtain ⟨hi,he⟩ := markedRestart.2 μ Ω P N B h a
  exact ⟨hi.comp (measurable_fst.prodMk ((history_meas a).comp measurable_snd))
    measurable_id,he⟩

lemma end_indep (h : Inputs μ P N B) (side : EndFixed) (T : ℕ) (t : Time) :
    let r := sampleRecord N B
    IndepFun (endRecord side T t ∘ r) (restRecord side T t ∘ r) P := by
  cases side
  · exact (split_records h t).1.symm
  · exact (split_records h T).1

lemma charge_law (h : Inputs μ P N B) (side : EndFixed) (u θ : ℝ)
    (b T : ℕ) (t : Time) (i : ℤ) :
    let r := sampleRecord N B
    let f := charge side u θ b T i
    IdentDistrib (f ∘ endRecord side T t ∘ r) (f ∘ r) P P := by
  cases side
  · exact (split_records h t).2.comp (charge_meas _ _ _ _ _ _)
  · refine (IdentDistrib.of_ae_eq
      ((charge_meas .input u θ b T i).comp_aemeasurable
        (split_records h T).2.aemeasurable_snd) ?_).symm
    filter_upwards [search_event h.1] with ω hw
    exact (past_charge (r := sampleRecord N B ω) hw.1.1 .input u θ b T i).symm

end TetrominoDeposition.Cell
