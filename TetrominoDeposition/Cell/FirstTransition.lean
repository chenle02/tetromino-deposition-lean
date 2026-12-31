/-
Le Chen. Common maximizing initial sites and the first change. Book, Chapters 13, 14 and 15.
For the comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by
Scott Armstrong. -/
module

public import TetrominoDeposition.Cell.TogetherStep

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {Y V : Pair} {Z W : Board} {p : Race} {h f : Profile ℝ}
  {i j k y c : ℤ} {e : Bool} {x r s a b u δ : ℝ} {A B C D : List Letter} {z : Letter} {w v : List Launch}

lemma first_change (hy : 1 ≤ y) (g : together y u A B) :
    ∃ C z D, A = C ++ z::D ∧ turns y u C z (D ++ B) := by
  induction A using List.reverseRecOn generalizing B with
  | nil => exact (separate_sources hy u B g).elim
  | append_singleton A z ih =>
    by_cases h : together y u A (z::B)
    · obtain ⟨C,z',D,rfl,hD⟩ := ih h
      exact ⟨C,z',D ++ [z],by simp,by simpa using hD⟩
    · exact ⟨A,z,[],rfl,h,g⟩

variable {z' : Letter} {E : List Letter}

lemma turns.not_later (g : turns y u A z B) (hg : turns y u C z' D)
    (hC : C = A ++ E) (hE : z::B = E ++ z'::D) : E = [] := by
  subst C
  cases E with
  | nil => rfl
  | cons l E =>
    cases List.cons.inj hE with
    | intro hl hE =>
      have h := g.2
      rw [hE] at h
      have ht := h.later
      rw [List.append_assoc,List.singleton_append,hl] at ht
      exact (hg.1 ht).elim

lemma turns.unique (g : turns y u A z B) (hg : turns y u C z' D)
    (hw : A ++ z::B = C ++ z'::D) : A = C ∧ z = z' ∧ B = D := by
  have h : A = C := by
    rcases List.append_eq_append_iff.mp hw with ⟨E,he,hE⟩|⟨E,he,hE⟩
    · rw [g.not_later hg he hE,List.append_nil] at he
      exact he.symm
    · rw [hg.not_later g he hE,List.append_nil] at he
      exact he
  subst C
  exact ⟨rfl,List.cons.inj (List.append_cancel_left hw)⟩

end Competition

end TetrominoDeposition.Cell
