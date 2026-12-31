/-
Le Chen. Paying for a window chosen from the ordinary list. Book, Chapters 13 and 14. For the
comparison, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.TurnRecord
public import TetrominoDeposition.Cell.InterleavedTurnClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {X U W R S : List Launch} {A D V H : List Letter} {z : Letter}
  {p q : ℤ → Bool} {j y k : ℤ} {u b : ℝ} {m : ℕ}

lemma filter_focus {E : Type} {f : E → Bool} {A H D : List E} {z : E}
    (g : H.filter f = A ++ z::D) :
    ∃ R S, H = R ++ z::S ∧ R.filter f = A ∧ S.filter f = D := by
  obtain ⟨R,V,rfl,hr,hv⟩ := List.filter_eq_append_iff.mp g
  obtain ⟨W,S,rfl,hw,_,hs⟩ := List.filter_eq_cons_iff.mp hv
  exact ⟨R ++ W,S,List.append_assoc .. |>.symm,
    by rw [List.filter_append,hr,List.filter_eq_nil_iff.mpr hw,List.append_nil],hs⟩

lemma normalized_view (hy : 1 ≤ y) (U W X : List Launch)
    (he : keepOrdinary X = A ++ z::D)
    (hp : p z.1 = true) (hs : separatedRows p (keepOrdinary X)) :
    let V := rows (opposite p) (keepOrdinary X)
    let K := rows p (keepOrdinary X) ++ V
    (priceRange y u b (U ++ X ++ W) ↔
      priceRange y u b (U ++ liftWord K ++ W)) ∧
    (turns y u (keepOrdinary U ++ A) z (D ++ keepOrdinary W) ↔
      turns y u (keepOrdinary U ++ rows p A) z
        (rows p D ++ V ++ keepOrdinary W)) := by
  intro V K
  rw [he] at hs
  obtain ⟨h,g⟩ := interleavedTurn y hy u p (keepOrdinary U) A z D (keepOrdinary W) hp hs
  have hv : V = rows (opposite p) (A ++ D) := by dsimp only [V]; rw [he,(rows_focus hp A D).2]
  have hk : K = rows p A ++ z::(rows p D ++ rows (opposite p) (A ++ D)) := by
    dsimp only [K]
    rw [hv,he,(rows_focus hp A D).1,List.append_assoc,List.cons_append]
  refine ⟨?_,by rw [hv]; exact g⟩
  have eq : suffixHeight u (U ++ X ++ W) = suffixHeight u (U ++ liftWord K ++ W) := by
    simp only [suffixHeight,keep_add,lift_keep,List.foldr_append]
    rw [he,hk,h]
    rfl
  unfold priceRange
  rw [eq]

end Competition

end TetrominoDeposition.Cell
