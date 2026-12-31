/-
Le Chen. The deterministic cut in the line model. Book, Chapters 2 and 4.
-/
module

public import TetrominoDeposition.Cell.UnusedMarks
public import TetrominoDeposition.Cell.SeparateRest
public import TetrominoDeposition.Graphical.Stop

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}

abbrev Catalogue := Counts × Marks

def atCut (a : Time) (z : Catalogue) : Catalogue := stopped z.1 z.2 a

def cutPair (a : Time) (z : Catalogue) : Catalogue × Catalogue :=
  (atCut a z,resumeAt a z)

/-- Supply the unused marks from a second copy, still splitting
the counts of a single copy. -/
def copyMarks (a : Time) (z : Counts × Marks × Marks) : Catalogue × Catalogue :=
  (stopped z.1 z.2.1 a,(elapsed a z.1,z.2.2))

lemma atCut_meas (a : Time) : Measurable (atCut a) := measurable_stopped a

lemma cutPair_meas (a : Time) : Measurable (cutPair a) :=
  (atCut_meas a).prodMk (resume_meas a)

lemma copyMarks_meas (a : Time) : Measurable (copyMarks a) :=
  ((measurable_stopped a).comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
    (((elapsed_meas a).comp measurable_fst).prodMk measurable_snd.snd)

lemma replace_marks (h : Inputs μ P N B) (a : Time) (Q : Measure Counts) :
    let R := P.map B
    (Q.prod R).map (cutPair a) = (Q.prod (R.prod R)).map (copyMarks a) := by
  have : IsProbabilityMeasure (P.map B) :=
    (Measure.isProbabilityMeasure_map_iff h.2.1.aemeasurable).mpr inferInstance
  refine map_by_sections (cutPair_meas a) (copyMarks_meas a) fun n => ?_
  let c := fun i => n i a
  have h₁ := separate_rest h.2.1 (consumed_meas c) (unused_meas c)
    (unused_independent h c) (unused_law h c)
  let k := fun z : Marks × Marks => ((spent a n,z.1),(elapsed a n,z.2))
  have mk : Measurable k := by unfold k; fun_prop
  have he := congrArg (Measure.map k) h₁
  rw [Measure.map_map mk ((consumed_meas c).prodMk (unused_meas c)),
    Measure.map_map mk ((consumed_meas c).prodMap measurable_id)] at he
  exact he

end TetrominoDeposition.Cell
