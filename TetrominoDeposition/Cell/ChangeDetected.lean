/-
Le Chen. Common maximizing initial sites and the first change. Book, Chapters 13, 14 and 15.
For the comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by
Scott Armstrong. -/
module

public import TetrominoDeposition.Cell.SearchWinners

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {n : Counts} {α : unitInterval}
  {y i j : ℤ} {u : ℝ} {s t r : Time} {B R : Bits} {W : List Letter}
  {h : Profile ℝ} {Z : Board}

lemma final_common (hy : 1 ≤ y) (u : ℝ) (W : List Letter) :
    together y u W [] ↔ hasChange y u W := by
  constructor
  · intro h
    obtain ⟨A,z,B,he,hb⟩ := (commonTurn y hy u).1 W [] h
    exact ⟨A,z,B,he,by simpa using hb⟩
  · rintro ⟨A,z,B,rfl,hb⟩
    have h := hb.2
    have ht : together y u ((A ++ [z]) ++ B) [] :=
      together.later (by simpa using h)
    simpa using ht

lemma same_detected (hn : good n) (hy : 1 ≤ y) (t : Time) :
    ∀ᶠ q : ℕ in atTop, ∀ (B : Bits) (u : ℝ),
      let W := keepOrdinary (supplied (-q : ℤ) (2*q+2) n B t)
      let H := W.foldr readRow (initialLine u)
      H 0 = flow realStep n (marks B) 0 (initialLine u) t 0 ∧
      H y = flow realStep n (marks B) 0 (initialLine u) t y ∧
      (∀ j, sharedAt (applyPair (start y 0) W) (initialLine u) (H 0) (H y) j ↔
        winsFrom n B t 0 u j ∧ winsFrom n B t y u j) ∧
      (sameInput n B t y u ↔ hasChange y u W) := by
  filter_upwards [read_all_profiles hn t 0,read_all_profiles hn t y] with q h₀ h₁ B u W H
  have e := both_reads hn (h₀ B) (h₁ B) u
  refine ⟨(h₀ B).final _,(h₁ B).final _,e,?_⟩
  rw [← final_common hy]
  exact (exists_congr e).symm

end Competition

end TetrominoDeposition.Cell
