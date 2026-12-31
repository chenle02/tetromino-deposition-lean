/-
Le Chen. Paying for a window chosen from the ordinary list. Book, Chapters 13 and 14. For the
comparison, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.RecordCover

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {X U W R S : List Launch} {A D V H : List Letter} {z : Letter}
  {p q : ℤ → Bool} {j y k : ℤ} {u b : ℝ} {m : ℕ}

def retains (p : ℤ → Bool) (z : Launch) : Bool :=
  match z.1 with
  | none => true
  | some j => p j

def takePart (p : ℤ → Bool) (X : List Launch) := X.filter (retains p)

lemma take_ordinary (p : ℤ → Bool) (X : List Launch) :
    keepOrdinary (takePart p X) = rows p (keepOrdinary X) := by
  induction X with
  | nil => rfl
  | cons z X ih =>
    rcases z with ⟨_|j,e⟩
    · simpa [takePart,List.filter_cons,retains,keepOrdinary] using ih
    · cases h : p j <;>
        simp [takePart,retains,keepOrdinary,rows,h] at ih ⊢ <;> exact ih

namespace GapTag

variable (J : GapTag)

def pair (X : List Launch) : Prop :=
  (∃ e : Bool, takePart J.part X =
    liftWord (J.A ++ [J.z]) ++ (none,e)::(none,true)::liftWord J.D) ∧
  rows (opposite J.part) (keepOrdinary X) = J.V

variable {J}

lemma pair.hit (h : J.pair X) : J.hit X := by
  obtain ⟨⟨e,he⟩,hv⟩ := h
  refine ⟨?_,hv⟩
  rw [← take_ordinary,he,keep_add,lift_keep]
  change J.A ++ [J.z] ++ keepOrdinary (liftWord J.D) = J.inside
  rw [lift_keep,List.append_assoc,List.singleton_append]
  rfl

lemma pair.split (h : J.pair X) :
    ∃ R S e, X = R ++ (some J.z.1,J.z.2)::S ∧
      takePart J.part R = liftWord J.A ∧
      takePart J.part S = (none,e)::(none,true)::liftWord J.D := by
  obtain ⟨e,he⟩ := h.1
  rw [liftWord,List.map_append,List.append_assoc,List.map_singleton,List.singleton_append] at he
  obtain ⟨R,S,hx,hr,hs⟩ := filter_focus he
  exact ⟨R,S,e,hx,hr,hs⟩

end GapTag

end Competition

end TetrominoDeposition.Cell
