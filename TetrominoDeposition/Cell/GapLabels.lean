/-
Le Chen. Paying for a window chosen from the ordinary list. Book, Chapters 13 and 14. For the
comparison, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.EraseDecode

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {d : ℤ} {L : ℕ} [NeZero L] {s t T : Time}
  {U W X A D V : List (Label L)} {p : ℤ → Bool} {J : GapTag}
  {y : ℤ} {u b : ℝ} {m : ℕ}

namespace GapTag

def chosen (J : GapTag) (U X W : List Launch) : Prop := U = J.U ∧ W = J.W ∧ J.hit X

def success (J : GapTag) (U X W : List Launch) : Prop := U = J.U ∧ W = J.W ∧ J.pair X

/-- A label record for one physical record. The two inner lists
split precisely after the changing launch. -/
structure Labels (J : GapTag) (d : ℤ) (U W A D V : List (Label L)) : Prop where
  before : U.map (decode d) = J.U
  after : W.map (decode d) = J.W
  outside : V.map (decode d) = liftWord J.V
  front : A.map (decode d) = liftWord (J.A ++ [J.z])
  back : D.map (decode d) = liftWord J.D
  good : ∀ z ∈ A ++ D, mask d J.part z.1 = true ∧ z.1 ≠ lastLabel L
  far : ∀ z ∈ V, mask d J.part z.1 = false

lemma chosen.labels (h : J.chosen (U.map (decode d)) (X.map (decode d)) (W.map (decode d))) :
    ∃ A D V, J.Labels d U W A D V := by
  have he := erased_decode X d J.part
  rw [h.2.2.1,inside,show J.A ++ J.z::J.D = (J.A ++ [J.z]) ++ J.D by simp,
    liftWord,List.map_append] at he
  obtain ⟨A,D,hs,ha,hd⟩ := List.map_eq_append_iff.mp he
  refine ⟨A,D,outsidePart (mask d J.part) X,h.1,h.2.1,?_,ha,hd,?_,?_⟩
  · rw [outside_decode,h.2.2.2]
  · intro z hz
    rw [← hs] at hz
    obtain ⟨hz,hi⟩ := List.mem_filter.mp hz
    exact ⟨(List.mem_filter.mp hz).2,by simpa using hi⟩
  · intro z hz
    simpa using (List.mem_filter.mp hz).2

lemma Labels.length (h : J.Labels d U W A D V) :
    A.length + D.length = J.inside.length := by
  have ha := congrArg List.length h.front
  have hd := congrArg List.length h.back
  simp [inside,liftWord] at ha hd ⊢
  omega

end GapTag

end Competition

end TetrominoDeposition.Cell
