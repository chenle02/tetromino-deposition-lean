/-
Le Chen. Common maximizing initial sites and the first change. Book, Chapters 13, 14 and 15.
For the comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by
Scott Armstrong. -/
module

public import TetrominoDeposition.Cell.TurnSwap

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {Y : Pair} {Z : Board} {h f : Profile ℝ} {y i j k : ℤ} {u a : ℝ}
  {P A B Q C D : List Letter} {z w : Letter} {p : ℤ → Bool}

structure RowEffect (A B : List Letter) : Prop where
  read : ∀ h, A.foldr readRow h = B.foldr readRow h
  actOn : ∀ Y, applyPair Y A = applyPair Y B

lemma apply_more (Y : Pair) (A B : List Letter) :
    applyPair Y (A ++ B) = applyPair (applyPair Y A) B := by
  rw [applyPair,List.foldl_append]
  rfl

lemma RowEffect.refl (A : List Letter) : RowEffect A A := ⟨fun _ => rfl,fun _ => rfl⟩

lemma RowEffect.trans (s : RowEffect A B) (t : RowEffect B C) : RowEffect A C :=
  ⟨fun h => (s.read h).trans (t.read h),fun Y => (s.actOn Y).trans (t.actOn Y)⟩

lemma RowEffect.append (s : RowEffect A B) (t : RowEffect C D) :
    RowEffect (A ++ C) (B ++ D) := by
  constructor
  · intro h
    rw [List.foldr_append,List.foldr_append,t.read,s.read]
  · intro Y
    rw [apply_more,apply_more,s.actOn,t.actOn]

lemma RowEffect.cons (s : RowEffect A B) (z : Letter) : RowEffect (z::A) (z::B) :=
  (RowEffect.refl [z]).append s

lemma RowEffect.split (s : RowEffect A B) (t : RowEffect C D) (y : ℤ) (u : ℝ) :
    together y u A C ↔ together y u B D := by
  simp only [together,t.read,s.read,s.actOn]

lemma RowEffect.turn (s : RowEffect A B) (t : RowEffect C D) (z : Letter) (y : ℤ) (u : ℝ) :
    turns y u A z C ↔ turns y u B z D :=
  and_congr (s.split (t.cons z) y u).not ((s.append (.refl [z])).split t y u)

lemma distant.swap (g : distant z w) (A : List Letter) :
    RowEffect (z::w::A) (w::z::A) := by
  refine ⟨fun h => g.read _,?_⟩
  intro Y
  change applyPair (act (act Y z.1 z.2) w.1 w.2) A =
    applyPair (act (act Y w.1 w.2) z.1 z.2) A
  rw [g.pair]

lemma move_row (z : Letter) (g : ∀ w ∈ A, distant z w) (B : List Letter) :
    RowEffect (z :: (A ++ B)) (A ++ z :: B) := by
  induction A with
  | nil => exact .refl _
  | cons w A ih =>
    exact ((g w (by simp)).swap _).trans
      ((ih (fun v hv => g v (List.mem_cons_of_mem _ hv))).cons w)

end Competition

end TetrominoDeposition.Cell
