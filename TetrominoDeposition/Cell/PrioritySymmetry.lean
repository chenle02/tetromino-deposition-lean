/-
Le Chen. Marked descendants on the line. Book, Chapters 13 and 14.
-/
module

public import TetrominoDeposition.Cell.PriorityLaw
public import TetrominoDeposition.Cell.ReflectInputs

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped ENNReal

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {B R : Ω → Bits} {α β : unitInterval} {r t : Time}
  {p : ParentHistory} {y : ℤ}

lemma move_measurable (d : ℤ) : Measurable (moveHistory d) := by
  have mn : Measurable (shift d : Counts → Counts) :=
    Measurable.of_eval fun i => measurable_pi_apply (i+d)
  have mb : Measurable fun b : Bits => b ∘ bitShift d :=
    Measurable.of_eval fun i => measurable_pi_apply (bitShift d i)
  exact ((mn.comp measurable_fst.fst).prodMk (mb.comp measurable_fst.snd)).prodMk
    (mb.comp measurable_snd)

omit [IsProbabilityMeasure P] in
lemma moved_priorities (hr : Priorities β P N B R) (d : ℤ) :
    Priorities β P (fun ω => shift d (N ω)) (fun ω => B ω ∘ bitShift d)
      (fun ω => R ω ∘ bitShift d) := by
  have mn : Measurable (shift d : Counts → Counts) :=
    Measurable.of_eval fun i => measurable_pi_apply (i+d)
  have mb : Measurable fun b : Bits => b ∘ bitShift d :=
    Measurable.of_eval fun i => measurable_pi_apply (bitShift d i)
  exact ⟨mb.comp hr.1,hr.2.1.comp ((mn.comp measurable_fst).prodMk
    (mb.comp measurable_snd)) mb,hr.2.2.1.precomp (bitShift_inj d),
      fun i => hr.2.2.2 (bitShift d i)⟩

lemma moved_law (h : MarkedClocks α P N B) (hr : Priorities β P N B R) (d : ℤ) :
    IdentDistrib (moveHistory d ∘ parentRecord N B R) (parentRecord N B R) P P :=
  priority_law (shifted_inputs h d) (moved_priorities hr d) h hr

lemma fair_not (h : (β:ℝ) = 1/2) :
    HasLaw Bool.not (bernoulliMeasure true false β) (bernoulliMeasure true false β) := by
  have he : unitInterval.symm β = β := by
    ext
    rw [unitInterval.coe_symm_eq,h]
    norm_num
  refine ⟨(measurable_of_countable Bool.not).aemeasurable,?_⟩
  rw [map_bernoulliMeasure,bernoulliMeasure_def,bernoulliMeasure_def,he]
  exact add_comm _ _

end TetrominoDeposition.Cell
