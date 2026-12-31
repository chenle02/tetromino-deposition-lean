/-
Le Chen. Marked descendants on the line. Book, Chapters 13 and 14.
-/
module

public import TetrominoDeposition.Cell.PrioritySymmetry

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

omit [IsProbabilityMeasure P] in
lemma turned_priorities (hr : Priorities β P N B R) (hb : (β:ℝ) = 1/2) :
    Priorities β P (reflectCounts ∘ N) (reflectBits ∘ B) (turnBits ∘ R) := by
  have mn : Measurable reflectCounts := Measurable.of_eval fun i => measurable_pi_apply (-i)
  have mb : Measurable reflectBits :=
    Measurable.of_eval fun i => measurable_pi_apply (spatialBit i)
  have hm := measurable_of_countable Bool.not
  have mt : Measurable turnBits := Measurable.of_eval fun i => hm.comp mb.eval
  have he : Injective spatialBit := by
    rintro ⟨x,i⟩ ⟨y,j⟩
    simp [spatialBit]
  refine ⟨mt.comp hr.1,hr.2.1.comp ((mn.comp measurable_fst).prodMk (mb.comp measurable_snd))
    mt,(hr.2.2.1.precomp he).comp (fun _ => Bool.not) (fun _ => hm),?_⟩
  exact fun i => (fair_not hb).comp (hr.2.2.2 (spatialBit i))

lemma turned_law (h : MarkedClocks α P N B) (hr : Priorities β P N B R)
    (hb : (β:ℝ) = 1/2) :
    IdentDistrib (turnHistory ∘ parentRecord N B R) (parentRecord N B R) P P :=
  priority_law (reflect_inputs h) (turned_priorities hr hb) h hr

end TetrominoDeposition.Cell
