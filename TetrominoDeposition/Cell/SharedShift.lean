/-
Le Chen. Common maximizing initial sites and the first change. Book, Chapters 13, 14 and 15.
For the comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by
Scott Armstrong. -/
module

public import TetrominoDeposition.Cell.ChangeDetectionTarget
public import TetrominoDeposition.Cell.PrefixPrice

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {Y V : Pair} {Z W : Board} {p : Race} {h f : Profile ℝ}
  {i j k y c : ℤ} {e : Bool} {x r s a b u δ : ℝ} {A B C D : List Letter} {z : Letter} {w v : List Launch}

lemma shift_offer (Z : Board) (a : ℝ) (i : ℤ) (e : Bool) (j : ℤ) :
    spread (fun l => Z l + (a:Value)) i e j = spread Z i e j + (a:Value) := by
  by_cases hj : j = i
  · subst j
    rw [at_launch,at_launch,add_right_comm]
  · simp only [spread,ite_eq_right hj]
    split
    · rw [max_add_add_right]
    · rfl

lemma reprice (y : ℤ) (a : ℝ) (A : List Letter) :
    search y a A = fun j => search y 0 A j + (a:Value) := by
  induction A using List.reverseRecOn with
  | nil =>
    funext j
    by_cases hh : j = y <;> simp [search,source,hh]
  | append_singleton A z ih =>
    have hs (r : ℝ) : search y r (A ++ [z]) = spread (search y r A) z.1 z.2 := by
      rw [search,List.foldl_append]
      rfl
    rw [hs,hs,ih]
    funext j
    exact shift_offer _ _ _ _ _

lemma common_price (y : ℤ) (a : ℝ) (A : List Letter) (h : Profile ℝ) (x r : ℝ) :
    shared (applyPair (start y a) A) h x (r+a) ↔
      shared (applyPair (start y 0) A) h x r := by
  rw [pair_entries,pair_entries]
  unfold shared sharedAt
  apply exists_congr
  intro j
  dsimp only
  rw [reprice y a]
  rw [add_right_comm _ (a:Value),WithBot.coe_add,
    WithBot.add_right_inj (by simp : (a:Value) ≠ ⊥)]

lemma common_split (y : ℤ) (u a : ℝ) (A B : List Letter) :
    let h := B.foldr readRow (fun j => u*(j:ℝ))
    let H := (A ++ B).foldr readRow (fun j => u*(j:ℝ))
    shared (applyPair (start y a) A) h (H 0) (H y+a) ↔ together y u A B := by
  dsimp only
  rw [common_price,List.foldr_append]
  rfl

end Competition

end TetrominoDeposition.Cell
