/-
Le Chen. Marks in independent children at fixed parent exterior. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripMarksOne
public import TetrominoDeposition.Cell.StripMarksProduct
public import TetrominoDeposition.Cell.StripListsClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Chord

open StripMarks

universe v

/-- Apply the fixed-list product law before the adaptive union. -/
theorem stripMarks : StripMarks.{v} := by
  intro n r A S ha hs hr Ω _ P _ D hi hd M p
  have ha' := zero_lt_one.trans_le ha
  have h : ∀ i k, MeasurableSet (M i k) ∧ P.real (M i k) ≤ p := by
    intro i k
    obtain ⟨hm,hb,he⟩ := hd i k
    exact one_mark ha' hs hr hm hb he
  have hm {m : ℕ} {f : Fin m → Fin n} (hf : StrictMono f) (x : Fin m → ℤ) :=
    fixed_list hi (A:=A) (S:=S) (p:=p) (fun i k => (h i k).2) hf x
  refine ⟨h,fun _ _ hf x => hm hf x,?_⟩
  intro j K L
  exact (stripListBound.{v} n j K L).2.2 Ω P M p (by unfold p; positivity)
    (fun i k _ => (h i k).1.nullMeasurableSet) (fun q hq => hm hq.1 q.2)

end TetrominoDeposition.Cell
