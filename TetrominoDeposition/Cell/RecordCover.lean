/-
Le Chen. Paying for a window chosen from the ordinary list. Book, Chapters 13 and 14. For the
comparison, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.RecordView

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {X U W R S : List Launch} {A D V H : List Letter} {z : Letter}
  {p q : ℤ → Bool} {j y k : ℤ} {u b : ℝ} {m : ℕ}

lemma tag_cover (hy : 1 ≤ y) (hr : priceRange y u b (U ++ X ++ W))
    (ht : shortTurn y u m U X W) :
    ∃ J : GapTag, J.valid y u b m ∧ U = J.U ∧ W = J.W ∧ J.hit X := by
  obtain ⟨A,z,D,he,hg,p,hp,hs,hl⟩ := ht
  let q := leastRows (keepOrdinary X) z.1
  have hq : q z.1 = true := least_self _ _
  have hsz := (rows_size (p:=q) (q:=p)
    (fun _ h => in_least.mp h p hp hs) (keepOrdinary X)).trans hl
  let J : GapTag := ⟨U,W,rows q A,z,rows q D,rows (opposite q) (keepOrdinary X)⟩
  have hi : rows q (keepOrdinary X) = J.inside := by rw [he]; exact (rows_focus hq A D).1
  have hn : rows q (keepOrdinary X) ++ rows (opposite q) (keepOrdinary X) = J.normal :=
    congrArg (· ++ J.V) hi
  have hj : J.part = q := by
    apply least_same
    intro w
    rw [← hn]
    exact rows_union _ _ _
  obtain ⟨hx,hx'⟩ := normalized_view (u:=u) (b:=b) hy U W X he hq (least_sep _ _)
  refine ⟨J,⟨by rw [← hi]; exact hsz,?_,hx'.mp hg⟩,rfl,rfl,?_⟩
  · have ht := hx.mp hr
    rw [hn] at ht
    exact ht
  · rw [GapTag.hit,hj]
    exact ⟨hi,rfl⟩

namespace GapTag

variable {J : GapTag}

lemma hit.view (h : J.hit X) (hy : 1 ≤ y) (g : J.valid y u b m)
    (he : keepOrdinary X = A ++ J.z::D) (ha : rows J.part A = J.A)
    (hd : rows J.part D = J.D) :
    priceRange y u b (J.U ++ X ++ J.W) ∧
    turns y u (keepOrdinary J.U ++ A) J.z (D ++ keepOrdinary J.W) := by
  obtain ⟨hr,hg⟩ := normalized_view (b:=b) (u:=u) hy J.U J.W X he J.center h.sep
  rw [h.1,h.2] at hr
  rw [ha,hd,h.2] at hg
  exact ⟨hr.mpr g.2.1,hg.mpr g.2.2⟩

lemma hit.event (h : J.hit X) (hy : 1 ≤ y) (g : J.valid y u b m) :
    priceRange y u b (J.U ++ X ++ J.W) ∧ shortTurn y u m J.U X J.W := by
  obtain ⟨A,D,he,ha,hd⟩ := filter_focus (f:=fun z : Letter => J.part z.1)
    (A:=J.A) (z:=J.z) (D:=J.D) (H:=keepOrdinary X) h.1
  obtain ⟨hr,hg⟩ := h.view hy g he ha hd
  exact ⟨hr,A,J.z,D,he,hg,J.part,J.center,h.sep,by rw [h.1]; exact g.1⟩

end GapTag

end Competition

end TetrominoDeposition.Cell
