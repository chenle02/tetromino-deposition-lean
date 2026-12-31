/-
Le Chen. Paying for a window chosen from the ordinary list. Book, Chapters 13 and 14. For the
comparison, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.RecordCover
public import TetrominoDeposition.Cell.CommonTurnClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {X U W R S : List Launch} {A D V H : List Letter} {z : Letter}
  {p q : ℤ → Bool} {j y k : ℤ} {u b : ℝ} {m : ℕ}

namespace GapTag

variable {J K : GapTag}

lemma hit.split (h : J.hit X) (hy : 1 ≤ y) (g : J.valid y u b m) :
    ∃ A D, keepOrdinary X = A ++ J.z::D ∧ rows J.part A = J.A ∧
      rows J.part D = J.D ∧ turns y u (keepOrdinary J.U ++ A) J.z (D ++ keepOrdinary J.W) := by
  obtain ⟨A,D,he,ha,hd⟩ := filter_focus (f:=fun z : Letter => J.part z.1)
    (A:=J.A) (z:=J.z) (D:=J.D) (H:=keepOrdinary X) h.1
  exact ⟨A,D,he,ha,hd,(h.view hy g he ha hd).2⟩

lemma hit.unique (h : J.hit X) (h' : K.hit X) (hy : 1 ≤ y)
    (g : J.valid y u b m) (g' : K.valid y u b m) (hu : J.U = K.U) (hw : J.W = K.W) :
    J = K := by
  obtain ⟨A,D,he,ha,hd,ht⟩ := h.split hy g
  obtain ⟨F,G,hf,ha',hd',ht'⟩ := h'.split hy g'
  rw [hu,hw] at ht
  obtain ⟨hA,hz,hD⟩ := ht.unique ht' (by
    simpa only [List.append_assoc,List.cons_append] using
      congrArg (fun H => keepOrdinary K.U ++ H ++ keepOrdinary K.W) (he.symm.trans hf))
  have eA := List.append_cancel_left hA
  have eD := List.append_cancel_right hD
  have hp : J.part = K.part := by rw [h.part_eq,h'.part_eq,hz]
  have a : J.A = K.A := by rw [← ha,← ha',hp,eA]
  have d : J.D = K.D := by rw [← hd,← hd',hp,eD]
  have v : J.V = K.V := by rw [← h.2,← h'.2,hp]
  cases J
  cases K
  rw [GapTag.mk.injEq]
  exact ⟨hu,hw,a,hz,d,v⟩

end GapTag

end Competition

end TetrominoDeposition.Cell
