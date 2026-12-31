/-
Le Chen. Paying for a window chosen from the ordinary list. Book, Chapters 13 and 14. For the
comparison, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.TaggedLaunches

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {X U W R S : List Launch} {A D V H : List Letter} {z : Letter}
  {p q : ℤ → Bool} {j y k : ℤ} {u b : ℝ} {m : ℕ}

lemma extra_room {Z : List Launch} {e : Bool}
    (hs : takePart p S = (none,e)::(none,true)::Z)
    (ht : ∀ w ∈ keepOrdinary S, p w.1 ≠ true → w.1 ≠ k ∧ w.1 ≠ k+1) (W : List Launch) :
    room k (S ++ W) := by
  obtain ⟨R,T,hS,hr,_,he⟩ := List.filter_eq_cons_iff.mp hs
  obtain ⟨B,C,hT,hb,_,_⟩ := List.filter_eq_cons_iff.mp he
  subst T S
  refine ⟨R,B,C ++ W,e,by simp,?_⟩
  rintro ⟨_|j,a⟩ hw
  · simp
  · have g : ¬retains p (some j,a) := by
      rcases List.mem_append.mp hw with h|h
      · exact hr _ h
      · exact hb _ h
    have hg : (j,a) ∈ keepOrdinary (R ++ (none,e)::(B ++ (none,true)::C)) := by
      apply List.mem_filterMap.mpr
      refine ⟨(some j,a),?_,rfl⟩
      rcases List.mem_append.mp hw with h|h <;> simp [h]
    simpa using ht (j,a) hg g

lemma focus_room {Z : List Launch} {e : Bool}
    (hp : p z.1 = true) (sep : separatedRows p (A ++ z::keepOrdinary S))
    (hs : takePart p S = (none,e)::(none,true)::Z)
    (ha : z.1 - 2 ≤ k) (hb : k+1 ≤ z.1 + 2) (W : List Launch) :
    room k (S ++ W) := by
  apply extra_room hs
  intro w hw h
  have hd := sep z (by simp) w (by simp [hw]) (by rw [hp]; exact Ne.symm h)
  omega

end Competition

end TetrominoDeposition.Cell
