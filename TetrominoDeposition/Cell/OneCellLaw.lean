/-
Le Chen. The single cell on the line, score and height, reflection, and tilt. Book, Chapters 1
and 4.
-/
module

public import TetrominoDeposition.Cell.FlatScore

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {side : EndFixed} {u v : ℝ} {z : ℤ} {t : Time}

instance cellLaw_probability (α : unitInterval) : IsProbabilityMeasure (cellLaw α) := by
  unfold cellLaw
  infer_instance

lemma cell_mass (α : unitInterval) : (cellLaw α).real {g | interacting g} = (α : ℝ) := by
  apply bernoulliMeasure_real_apply_of_mem_of_notMem
  · exact (to_countable _).measurableSet
  · exact Or.inl rfl
  · rintro (h | ⟨j,hj,hp⟩)
    · cases h
    · rw [(cell_data _).1,Finset.mem_singleton] at hj
      exact hp.ne' hj

lemma cell_interacts (hα : 0 < (α:ℝ)) : 0 < cellLaw α {g | interacting g} := by
  by_contra! he
  have hz := cell_mass α
  rw [measureReal_def,nonpos_iff_eq_zero.mp he,ENNReal.toReal_zero] at hz
  exact hα.ne hz

lemma marks_meas : Measurable marks :=
  Measurable.of_eval fun j => (measurable_of_countable cell).comp (measurable_pi_apply j)

omit [IsProbabilityMeasure P] in
lemma cell_inputs (h : MarkedClocks α P N B) : Inputs (cellLaw α) P N (marks ∘ B) := by
  have mm := measurable_of_countable cell
  have hl : HasLaw cell (cellLaw α) (bernoulliMeasure true false α) :=
    ⟨mm.aemeasurable,map_bernoulliMeasure _ _ _ _⟩
  exact ⟨h.1,marks_meas.comp h.2.1,h.2.2.1.comp measurable_id marks_meas,
    h.2.2.2.1.comp (fun _ => cell) (fun _ => mm),fun j => hl.comp (h.2.2.2.2 j)⟩

end TetrominoDeposition.Cell
