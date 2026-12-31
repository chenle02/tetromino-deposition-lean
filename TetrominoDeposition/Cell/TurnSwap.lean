/-
Le Chen. Common maximizing initial sites and the first change. Book, Chapters 13, 14 and 15.
For the comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by
Scott Armstrong. -/
module

public import TetrominoDeposition.Cell.BoundaryTurn

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {Y : Pair} {Z : Board} {h f : Profile ℝ} {y i j k : ℤ} {u a : ℝ}
  {P A B Q C D : List Letter} {z w : Letter} {p : ℤ → Bool}

lemma distant.early (g : distant z w) (A B : List Letter) (y : ℤ) (u : ℝ) :
    together y u A (z::w::B) ↔ together y u A (w::z::B) := by
  simp only [together,List.foldr_cons,g.read]

lemma distant.late (g : distant z w) (A B : List Letter) (y : ℤ) (u : ℝ) :
    together y u ((A ++ [z]) ++ [w]) B ↔ together y u ((A ++ [w]) ++ [z]) B := by
  simp only [together,apply_last,g.pair,List.foldr_append,List.foldr_cons,List.foldr_nil,g.read]

lemma distant.across (hy : 1 ≤ y) (g : distant z w) (A B : List Letter) (u : ℝ) :
    turns y u A z (w::B) ↔ turns y u (A ++ [w]) z B := by
  constructor
  · intro h
    have hn := (g.early A B y u).not.mp h.1
    refine ⟨?_,(g.late A B y u).mp h.2.step⟩
    intro hs
    have hw : turns y u A w (z::B) := ⟨hn,hs⟩
    have hz := h.old hy
    rw [g.tie] at hz
    exact g.exclusive hz (hw.old hy)
  · intro h
    refine ⟨fun he => h.1 ((g.early A B y u).mp he).step,?_⟩
    by_contra hn
    have hw : turns y u (A ++ [z]) w B := ⟨hn,(g.late A B y u).mpr h.2⟩
    have hz := h.old_second hy g
    rw [g.symm.tie] at hz
    exact g.exclusive hz (hw.old_second hy g.symm)

lemma move_across (hy : 1 ≤ y) (hg : ∀ w ∈ D, distant z w) (A B : List Letter) (u : ℝ) :
    turns y u (A ++ D) z B ↔ turns y u A z (D ++ B) := by
  induction D generalizing A with
  | nil => simp
  | cons w D ih =>
    have hw := hg w (by simp)
    rw [show A ++ w::D = (A ++ [w]) ++ D by simp,List.cons_append]
    exact (ih (fun v hv => hg v (List.mem_cons_of_mem _ hv)) _).trans (hw.across hy A _ u).symm

end Competition

end TetrominoDeposition.Cell
