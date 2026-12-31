/-
Le Chen. Reach of one-cell paths on the line. Book, Chapters 13 and 14. Directions refer to
motion backwards from the output.
-/
module

public import TetrominoDeposition.Cell.ReachInterval

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {n : Counts} {b : Bits} {s r t : Time} {x y z : ℤ} {k : ℕ}

lemma earlier_cut {cs : List ℤ} {a : ℤ} (hst : s < t)
    (h : Route n (marks b) s y (Ioo s t) cs x a) :
    ∃ q : TrialCut s t, canReach n b s (trialTime q) x y := by
  cases h with
  | stop no =>
    obtain ⟨q,hq⟩ := trialTime_between hst
    exact ⟨⟨q,hq⟩,.of_route (.stop fun v hv => no v ⟨hv.1,hv.2.trans_lt hq.2⟩)⟩
  | step hu fire hit last read tail =>
    obtain ⟨q,hq⟩ := trialTime_between hu.2
    exact ⟨⟨q,hu.1.trans hq.1,hq.2⟩,.of_route (.step ⟨hu.1,hq.1.le⟩ fire hit
      (fun v hv => last v ⟨hv.1,hv.2.trans_lt hq.2⟩) read tail)⟩

lemma cell_neighbor {g : Mark} {c i : ℤ} (hf : fires n (marks b) i r g)
    (hit : y-i ∈ footprint g) (read : c ∈ readers g) :
    i = y ∧ (c = 0 ∨ (b (y,leftLim (n y) r) = true ∧ c ≤ 1)) := by
  rw [← hf.2] at hit read
  simp only [marks,(cell_data _).1,Finset.mem_singleton,sub_eq_zero] at hit
  subst i
  refine ⟨rfl,?_⟩
  simp only [marks,(cell_data _).2.1] at read
  cases he : b (y,leftLim (n y) r) <;> simp [he] at read ⊢ <;> omega

end TetrominoDeposition.Cell
