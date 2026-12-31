/-
Le Chen. Paying for a window chosen from the ordinary list. Book, Chapters 13 and 14. For the
comparison, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.TwoGaps
public import TetrominoDeposition.Cell.UniqueRecord

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {X U W R S : List Launch} {A D V H : List Letter} {z : Letter}
  {p q : ℤ → Bool} {j y k : ℤ} {u b : ℝ} {m : ℕ}

lemma turn_room_gain (hy : 1 ≤ y)
    (hp : p z.1 = true) (sep : separatedRows p (keepOrdinary R ++ z::keepOrdinary S))
    {e : Bool} {Z : List Launch} (hs : takePart p S = (none,e)::(none,true)::Z)
    (hr : priceRange y u b (U ++ (R ++ (some z.1,z.2)::S) ++ W))
    (gt : turns y u (keepOrdinary U ++ keepOrdinary R) z (keepOrdinary S ++ keepOrdinary W)) :
    roomGain y u b (U ++ (R ++ (some z.1,z.2)::S) ++ W) := by
  have he : U ++ (R ++ (some z.1,z.2)::S) ++ W =
      (U ++ R) ++ (some z.1,z.2)::(S ++ W) := by simp
  rw [he] at hr ⊢
  have hh : suffixHeight u (U ++ R ++ (some z.1,z.2)::(S ++ W)) =
      (keepOrdinary U ++ keepOrdinary R ++ z::(keepOrdinary S ++ keepOrdinary W)).foldr
        readRow (fun j => u*(j:ℝ)) := by
    rw [suffixHeight,keep_add,keep_letter z,keep_add,keep_add]
  unfold priceRange at hr
  rw [hh] at hr
  obtain ⟨hu,hx,hb,ht⟩ := hr
  obtain ⟨_,ha,hk,g⟩ := (commonTurn y hy u).2.2 _ _ _ gt b hx hb
  unfold roomGain
  rw [hh]
  exact (g (U ++ R) (S ++ W) (keep_add _ _) (keep_add _ _) hu ht
    (focus_room hp sep hs ha hk W)).2

lemma GapTag.pair.gain {J : GapTag} (h : J.pair X) (hy : 1 ≤ y)
    (g : J.valid y u b m) : roomGain y u b (J.U ++ X ++ J.W) := by
  obtain ⟨R,S,e,rfl,hr,hs⟩ := h.split
  have ha : rows J.part (keepOrdinary R) = J.A := by rw [← take_ordinary,hr,lift_keep]
  have hd : rows J.part (keepOrdinary S) = J.D := by
    rw [← take_ordinary,hs]
    exact lift_keep _
  have he : keepOrdinary (R ++ (some J.z.1,J.z.2)::S) =
      keepOrdinary R ++ J.z::keepOrdinary S := by rw [keep_add,keep_letter J.z]
  obtain ⟨ht,hg⟩ := h.hit.view hy g he ha hd
  exact turn_room_gain hy J.center (he ▸ h.hit.sep) hs ht hg

end Competition

end TetrominoDeposition.Cell
