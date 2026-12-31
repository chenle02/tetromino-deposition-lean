/-
Le Chen. Common maximizing initial sites and the first change. Book, Chapters 13, 14 and 15.
For the comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by
Scott Armstrong. -/
module

public import TetrominoDeposition.Cell.SharedShift

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {Y V : Pair} {Z W : Board} {p : Race} {h f : Profile ℝ}
  {i j k y c : ℤ} {e : Bool} {x r s a b u δ : ℝ} {A B C D : List Letter} {z : Letter} {w v : List Launch}

lemma shared.advance (g : shared Y (readRow (i,e) h) x r)
    (hl : evaluates Y.left (readRow (i,e) h) x)
    (hr : evaluates Y.right (readRow (i,e) h) r) :
    shared (act Y i e) h x r := by
  obtain ⟨j,hj,hj'⟩ := g
  obtain ⟨l,hl',hr'⟩ := walk_both Y.left Y.right i i j 0 e h (by simp)
  simp only [add_zero] at hr'
  exact ⟨l,le_antisymm ((evaluate_spread i e hl).2 ⟨l,rfl⟩) (hj.symm.trans_le hl'),
    le_antisymm ((evaluate_spread i e hr).2 ⟨l,rfl⟩) (hj'.symm.trans_le hr')⟩

lemma apply_last (Y : Pair) (A : List Letter) (z : Letter) :
    applyPair Y (A ++ [z]) = act (applyPair Y A) z.1 z.2 := by
  rw [applyPair,List.foldl_append]
  rfl

lemma together.step (g : together y u A (z::B)) :
    together y u (A ++ [z]) B := by
  rcases z with ⟨i,e⟩
  let h := B.foldr readRow (fun j => u*(j:ℝ))
  let f := readRow (i,e) h
  unfold together at *
  dsimp only [List.foldr_cons] at *
  rw [apply_last,List.foldr_append,List.foldr_cons,List.foldr_nil]
  refine shared.advance (i:=i) (e:=e) g ?_ ?_
  · rw [pair_entries]
    simpa only [zero_add] using wordDuality.1 A 0 0 f
  · rw [pair_entries]
    simpa only [zero_add] using wordDuality.1 A y 0 f

lemma together.later (g : together y u A (C ++ B)) : together y u (A ++ C) B := by
  induction C generalizing A with
  | nil => simpa using g
  | cons z C ih =>
    rw [show A ++ z::C = (A ++ [z]) ++ C by simp]
    exact ih g.step

lemma separate_sources (hy : 1 ≤ y) (u : ℝ) (B : List Letter) :
    ¬ together y u [] B := by
  rintro ⟨j,hj,hk⟩
  by_cases h0 : j = 0
  · have hn : j ≠ y := by omega
    simp [applyPair,start,hn] at hk
  · simp [applyPair,start,h0] at hj

end Competition

end TetrominoDeposition.Cell
