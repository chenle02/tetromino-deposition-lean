/-
Le Chen. The deterministic cut in the line model. Book, Chapters 2 and 4.
-/
module

public import TetrominoDeposition.Cell.RestartInputs
public import TetrominoDeposition.Cell.PastRead
public import TetrominoDeposition.Cell.FutureRead
public import TetrominoDeposition.Cell.ScoreFieldLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- Deterministic restart on the integer line, with the full catalogue,
all route choices and the joint fields of scores and least maximizers. -/
theorem markedRestart.{u} : MarkedRestart.{u} := by
  refine ⟨fun a => ⟨resume_meas a,fun _ hn => resume_routes hn a⟩,?_⟩
  intro μ _ Ω _ P _ N B h a
  let R := recordOf N B
  let X := fun ω => scores (N ω) (B ω)
  let past := fun ω => (atCut a (R ω),earlierScores a (X ω))
  let future := fun ω => (resumeAt a (R ω),laterScores a (X ω))
  let read := fun z : Catalogue => (z,readScores z)
  let prev := fun z : Catalogue => (z,earlierScores a (readScores z))
  have mr : Measurable read := measurable_id.prodMk scores_meas
  have mp : Measurable prev := measurable_id.prodMk ((earlier_meas a).comp scores_meas)
  have e := search_event h.1
  have ep : (prev ∘ atCut a ∘ R) =ᵐ[P] past :=
    e.mono fun ω hw => Prod.ext rfl (past_read hw.1 hw.2 (B ω) a)
  have ef : (read ∘ resumeAt a ∘ R) =ᵐ[P] future :=
    e.mono fun ω hw => Prod.ext rfl (future_read hw.1 hw.2 (B ω) a)
  have ex : (read ∘ R) =ᵐ[P] fun ω => (R ω,X ω) :=
    e.mono fun ω hw => Prod.ext rfl (scores_eq hw.1 hw.2 (B ω))
  obtain ⟨hi,hd⟩ := cut_inputs h a
  have he := hd.comp mr
  exact ⟨(hi.comp mp mr).congr ep ef,
    (IdentDistrib.of_ae_eq he.aemeasurable_fst ef).symm.trans
      (he.trans (IdentDistrib.of_ae_eq he.aemeasurable_snd ex))⟩

end TetrominoDeposition.Cell
