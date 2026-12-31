/-
Le Chen. Common maximizing initial sites and the first change. Book, Chapters 13, 14 and 15.
For the comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by
Scott Armstrong. -/
module

public import TetrominoDeposition.Cell.TurnContact

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {Y V : Pair} {Z W : Board} {p : Race} {h f : Profile ℝ}
  {i j k y c : ℤ} {e : Bool} {x r s a b u δ : ℝ} {A B C D : List Letter} {z : Letter} {w v : List Launch}

lemma original_contact (hy : 1 ≤ y) (g : turns y u A (i,e) B) (b : ℝ) :
    let H := (A ++ (i,e)::B).foldr readRow (fun j => u*(j:ℝ))
    let x := H 0
    let r := H y - u*y + b
    let k := (ordinaryRun y (b-u*y) (A ++ [(i,e)])).cut
    x ≤ r → r < x+1 → e = true ∧ i-2 ≤ k ∧ k+1 ≤ i+2 := by
  intro H x r k hxr hr
  have hg : turns y u (keepOrdinary (liftWord A)) (i,e) (keepOrdinary (liftWord B)) := by
    simpa only [lift_keep] using g
  have ht := physical_contact hy hg b
  dsimp only at ht
  rw [lift_keep,lift_keep] at ht
  have hv := (ht hxr hr).sites
  dsimp only [k]
  rw [ordinary_last]
  exact hv

lemma physical_gain (hy : 1 ≤ y)
    (g : turns y u (keepOrdinary w) (i,e) (keepOrdinary v)) (b : ℝ) :
    let H := (keepOrdinary w ++ (i,e)::keepOrdinary v).foldr readRow (fun j => u*(j:ℝ))
    let x := H 0
    let r := H y - u*y + b
    let k := (ordinaryRun y (b-u*y) (keepOrdinary w ++ [(i,e)])).cut
    x ≤ r → r < x+1 → 0 ≤ u → (x = r → u = 0) → room k v →
      let W := w ++ (some i,e)::v
      priced y u b (keepOrdinary W) = r ∧
      x+1 ≤ priced (y+1) u b (lineWord (runPair y u b) W) := by
  intro H x r k hxr hr hu hz hv
  have hh := extraGain y hy u b w i e v
  dsimp only at hh
  have hf : suffixHeight u (w ++ (some i,e)::v) = H := by
    rw [suffixHeight,keepOrdinary,List.filterMap_append]
    rfl
  rw [hf] at hh
  refine hh hu hxr hr hz (g.with_extra b).1 (g.with_extra b).2 ?_
  rw [runPair,change_cut _ _ w (i,e)]
  exact hv

end Competition

open Competition

theorem commonTurn : CommonTurn := by
  intro y hy u
  refine ⟨fun _ _ g => first_change hy g,fun _ _ _ _ _ _ h g hg => g.unique hg h,?_⟩
  rintro A ⟨i,e⟩ B g b H x r k hx hr
  have ht := original_contact hy g b hx hr
  refine ⟨ht.1,ht.2.1,ht.2.2,?_⟩
  intro w v hw hv hu hz hroom
  subst A B
  exact physical_gain hy g b hx hr hu hz hroom

end TetrominoDeposition.Cell
