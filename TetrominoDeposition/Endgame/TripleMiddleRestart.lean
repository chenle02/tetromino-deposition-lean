/-
Le Chen. Restart the clocks at the cut and retain only the second row. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleMiddleTarget
public import TetrominoDeposition.Cell.RestartClosure
public import TetrominoDeposition.Cell.OneCellLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Endgame.Triple.AtCut

open Graphical

variable {Ω : Type*} {data : LocalData Ω}

def input (data : LocalData Ω) (ω : Ω) : Counts × Marks :=
  (data.N ω, Cell.marks (data.A ω))

def past (data : LocalData Ω) (n : ℕ) (ω : Ω) : Counts × Marks :=
  stopped (data.N ω) (Cell.marks (data.A ω)) n

variable [MeasurableSpace Ω] {P : Measure Ω} {α : unitInterval}
  {g : Counts × Marks → Offers.Row}

lemma input_meas (hc : MarkedClocks α P data.N data.A) : Measurable (input data) :=
  hc.1.1.prodMk (Cell.marks_meas.comp hc.2.1)

lemma past_meas (hc : MarkedClocks α P data.N data.A) (n : ℕ) :
    Measurable (past data n) :=
  (measurable_stopped n).comp (input_meas hc)

lemma row_meas (hc : MarkedClocks α P data.N data.A) (n : ℕ) (hg : Measurable g) :
    Measurable (g ∘ Cell.resumeAt n ∘ input data) :=
  hg.comp ((Cell.resume_meas n).comp (input_meas hc))

/-- Project away the score fields. Only the future record is read by g. -/
lemma restart [IsProbabilityMeasure P] (hc : MarkedClocks α P data.N data.A)
    (n : ℕ) (hg : Measurable g) :
    let a := g ∘ input data
    let row := g ∘ Cell.resumeAt n ∘ input data
    HasLaw a (P.map a) P ∧ HasLaw row (P.map a) P ∧ IndepFun row (past data n) P := by
  obtain ⟨hi, he⟩ := Cell.markedRestart.2 (Cell.cellLaw α) Ω P data.N
    (Cell.marks ∘ data.A) (Cell.cell_inputs hc) n
  have hd := he.comp (hg.comp measurable_fst)
  exact ⟨⟨(hg.comp (input_meas hc)).aemeasurable, rfl⟩,
    ⟨hd.aemeasurable_fst, hd.map_eq⟩, hi.symm.comp (hg.comp measurable_fst) measurable_fst⟩

end TetrominoDeposition.Endgame.Triple.AtCut
