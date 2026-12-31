/-
Le Chen. Two extra launches following a shared optimum. Book, Chapters 13, 14 and 15. Chapter 13 of
the book credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.Opportunity
public import TetrominoDeposition.Cell.CutBarrier

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {Y V : Pair} {Z W : Board} {p : Race} {h f : Profile ℝ}
  {i j k y c : ℤ} {e : Bool} {x r s a b u δ : ℝ} {w v : List Launch}

lemma line_enlarged (w : List Launch) (p : Race) :
    (w.foldl send p).enlarged = applyPair p.enlarged (lineWord p w) := by
  induction w generalizing p with
  | nil => rfl
  | cons z w ih =>
    rw [List.foldl_cons,ih]
    rcases z with ⟨_|i,e⟩ <;> rfl

lemma suffix_cut (w v : List Launch) (i : ℤ) (e : Bool) (u : ℝ) :
    suffixHeight u (w ++ (some i,e)::v) =
      (keepOrdinary w).foldr readRow (readRow (i,e) (suffixHeight u v)) := by
  rw [suffixHeight,keepOrdinary,List.filterMap_append,List.foldr_append]
  rfl

lemma prefix_optimal (hy : 1 ≤ y) (u b : ℝ) (w v : List Launch) (i : ℤ) (e : Bool) :
    let p := w.foldl send (runPair y u b)
    let H := suffixHeight u (w ++ (some i,e)::v)
    Optimal p (readRow (i,e) (suffixHeight u v)) (H 0) (H y-u*y+b) := by
  refine ⟨aligned_fold w _ (aligned_start y hy _),?_,?_⟩
  · rw [line_projection,runPair,beginRace,pair_entries,suffix_cut]
    simpa only [zero_add] using wordDuality.1 (keepOrdinary w) 0 0
      (readRow (i,e) (suffixHeight u v))
  · rw [line_projection,runPair,beginRace,pair_entries,suffix_cut]
    have hh := wordDuality.1 (keepOrdinary w) y (b-u*y)
      (readRow (i,e) (suffixHeight u v))
    convert hh using 1
    ring

lemma terminal_bound {d : Bool} (hu : 0 ≤ u) (hz : x = r → u = 0)
    (hd : decides x r d)
    (hc : Carries d p (fun i => u*(i:ℝ)) x r) :
    ∃ j, ((x+1:ℝ):Value) ≤ account u u p.enlarged j := by
  obtain ⟨j,_,hj⟩ := hc
  refine ⟨j + lane d,hj.trans ?_⟩
  cases d
  · change x = r at hd
    apply le_max_of_le_right
    apply add_le_add le_rfl
    apply WithBot.coe_le_coe.mpr
    simp [hz hd]
  · apply le_max_of_le_left
    apply add_le_add le_rfl
    apply WithBot.coe_le_coe.mpr
    change u*(j:ℝ) ≤ u*(((j+1 : ℤ):ℝ))
    push_cast
    linarith

lemma payment (w : List Launch) {d : Bool} (b : ℝ) (hu : 0 ≤ u) (hz : x = r → u = 0)
    (hd : decides x r d)
    (hc : Carries d (w.foldl send (runPair y u b)) (fun i => u*(i:ℝ)) x r) :
    x+1 ≤ priced (y+1) u b (lineWord (runPair y u b) w) := by
  obtain ⟨j,hj⟩ := terminal_bound hu hz hd hc
  rw [line_enlarged] at hj
  have hg := price_account (y+1) u b u (b-u*y) (lineWord (runPair y u b) w)
    (by push_cast; ring)
  exact WithBot.coe_le_coe.mp (hj.trans (hg.2 ⟨j,rfl⟩))

end Competition

end TetrominoDeposition.Cell
