/-
Le Chen. Kernel input, first two clauses: the search is good and has exact depth almost
surely, and a spatially shifted restarted piece has the law of the record. Book, Chapter 14.
A step towards KernelSupply (Ages/InputTarget.lean).
-/
module

public import TetrominoDeposition.Ages.InputTarget
public import TetrominoDeposition.Cell.ScoreFieldLaw
public import TetrominoDeposition.Cell.RestartLaw
public import TetrominoDeposition.Cell.Translations
public import TetrominoDeposition.Cell.Field
public import TetrominoDeposition.Cell.Colour

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω)

/-- Clause 1 of `KernelInput`. -/
lemma kernel_search : ∀ᵐ ω ∂X.law, good (X.N ω) ∧ exactDepth (X.N ω) :=
  search_event X.clocks.1

/-- The restarted and truncated field, read from an input pair. -/
def cutOf (a p : ℝ) (q : Counts × Bits) : ClockField :=
  through (fun _ => X.physical p) (restart (fun _ => X.physical a) (fieldOf q.1 q.2))

lemma cutOf_meas (a p : ℝ) : Measurable (X.cutOf a p) := by
  have hm : Measurable (fun q : Counts × Bits => fieldOf q.1 q.2) :=
    Measurable.of_eval fun i => (stream_measurable i.2).eval
  exact (through_meas _).comp ((restart_meas _).comp hm)

/-- Reading the piece at shifted sites is reading the shifted input. -/
lemma piece_shift (a p : ℝ) (i : ℤ) (ω : Ω) :
    (fun b : Tag => X.piece a p ω (b.1+i,b.2)) =
      X.cutOf a p (shift i (X.N ω), X.B ω ∘ bitShift i) := rfl

/-- Clause 2 of `KernelInput`, for all real a and p. -/
lemma kernel_shift_law (a p : ℝ) (i : ℤ) :
    IdentDistrib (fun ω (b : Tag) => X.piece a p ω (b.1+i,b.2)) (X.record p) X.law X.law := by
  have h1 : IdentDistrib (fun ω => (shift i (X.N ω), X.B ω ∘ bitShift i))
      (fun ω => (X.N ω, X.B ω)) X.law X.law :=
    input_law (shifted_inputs X.clocks i) X.clocks
  have h2 := h1.comp (X.cutOf_meas a p)
  have h3 : IdentDistrib (restart (fun _ => X.physical a) ∘ clocksOf X.N X.B)
      (clocksOf X.N X.B) X.law X.law := restart_law X.clocks _
  have h4 := h3.comp (through_meas (fun _ => X.physical p))
  exact h2.trans h4

end TetrominoDeposition.Ages.Diagram
