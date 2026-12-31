module

public import TetrominoDeposition.Ring.Launch

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} {a : Letter L} {x z q : ℤ}

lemma lifted_column {j : ℤ} (he : a.1 + j = (x : ZMod L)) (c : ℤ) :
    ((x-j+c : ℤ) : ZMod L) = a.1 + c := by
  rw [Int.cast_add, Int.cast_sub, ← he, add_sub_cancel_right]

lemma Edge.le (he : Edge a x z q) (ha : Landing.width a.2 < L) (h : Surface L) :
    h z + (q : ℝ) ≤ launch h a x := by
  rcases he with ⟨j,hj,hx,c,hc,rfl,rfl⟩ | ⟨hoff,rfl,rfl⟩
  · rw [lifted_column (a:=a) hx, ← hx, on_foot ha hj]
    exact (Cell.real_row hj (fun b => h (a.1+b))).2 (mem_image_of_mem _ hc)
  · rw [off_foot _ _ _ hoff, Int.cast_zero, add_zero]

lemma Edge.reward (he : Edge a x z q) : q ≤ 4 := by
  rcases he with ⟨j,hj,_,c,hc,_,rfl⟩ | ⟨_,_,rfl⟩
  · exact (step_bounds a.2 j hj).2.2 c hc |>.2.2
  · decide

lemma best_edge (ha : Landing.width a.2 < L) (h : Surface L) (x : ℤ) :
    ∃ z q : ℤ, Edge a x z q ∧ launch h a x = h z + (q : ℝ) := by
  by_cases hit : ∃ j ∈ footprint a.2, a.1 + j = (x : ZMod L)
  · obtain ⟨j,hj,hx⟩ := hit
    obtain ⟨c,hc,he⟩ := (Cell.real_row hj (fun b => h (a.1+b))).1
    refine ⟨x-j+c,_,.inl ⟨j,hj,hx,c,hc,rfl,rfl⟩,?_⟩
    rw [lifted_column (a:=a) hx, ← hx, on_foot ha hj]
    exact he.symm
  · push Not at hit
    exact ⟨x,0,.inr ⟨hit,rfl,rfl⟩,by simp [off_foot a h _ hit]⟩

lemma stay_edge (a : Letter L) (x : ℤ) : ∃ q, Edge a x x q ∧ 0 ≤ q := by
  by_cases hit : ∃ j ∈ footprint a.2, a.1 + j = (x : ZMod L)
  · obtain ⟨j,hj,hx⟩ := hit
    obtain ⟨hr,hw,_⟩ := step_bounds _ _ hj
    exact ⟨_, .inl ⟨j,hj,hx,j,hr,by simp,rfl⟩, by omega⟩
  · push Not at hit
    exact ⟨0,.inr ⟨hit,rfl,rfl⟩,le_rfl⟩

lemma finite_edges (a : Letter L) (x : ℤ) :
    {p : ℤ × ℤ | Edge a x p.1 p.2}.Finite := by
  let f := fun p : ℤ × ℤ => (x - p.1 + p.2, weight a.2 p.1 p.2)
  have hf := ((footprint a.2).finite_toSet.prod (readers a.2).finite_toSet).image f
  refine (hf.insert (x,0)).subset ?_
  rintro ⟨z,q⟩ (⟨j,hj,_,c,hc,he,hq⟩ | ⟨_,he,hq⟩)
  · exact .inr ⟨(j,c),⟨hj,hc⟩,Prod.ext he.symm hq.symm⟩
  · exact .inl (Prod.ext he hq)

end TetrominoDeposition.Ring
