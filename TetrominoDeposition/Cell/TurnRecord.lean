/-
Le Chen. Paying for a window chosen from the ordinary list. Book, Chapters 13 and 14. For the
comparison, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.LeastRows
public import TetrominoDeposition.Cell.OrdinaryState

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {X U W R S : List Launch} {A D V H : List Letter} {z : Letter}
  {p q : ℤ → Bool} {j y k : ℤ} {u b : ℝ} {m : ℕ}

lemma keep_add (U W : List Launch) :
    keepOrdinary (U ++ W) = keepOrdinary U ++ keepOrdinary W :=
  List.filterMap_append

lemma keep_letter (z : Letter) (X : List Launch) :
    keepOrdinary ((some z.1,z.2)::X) = z :: keepOrdinary X := rfl

lemma rows_focus (hp : p z.1 = true) (A D : List Letter) :
    rows p (A ++ z::D) = rows p A ++ z::rows p D ∧
    rows (opposite p) (A ++ z::D) = rows (opposite p) (A ++ D) := by
  simp [rows,opposite,hp]

structure GapTag where
  U : List Launch
  W : List Launch
  A : List Letter
  z : Letter
  D : List Letter
  V : List Letter

instance : Countable GapTag :=
  Function.Injective.countable (f:=fun J : GapTag => (J.U,J.W,J.A,J.z,J.D,J.V)) (by
    rintro ⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩
    simp)

namespace GapTag

variable (J : GapTag)

def inside := J.A ++ J.z::J.D
def normal := J.inside ++ J.V
def part := leastRows J.normal J.z.1

def valid (y : ℤ) (u b : ℝ) (m : ℕ) : Prop :=
  J.inside.length ≤ m ∧
  priceRange y u b (J.U ++ liftWord J.normal ++ J.W) ∧
  turns y u (keepOrdinary J.U ++ J.A) J.z (J.D ++ J.V ++ keepOrdinary J.W)

def hit (X : List Launch) : Prop :=
  rows J.part (keepOrdinary X) = J.inside ∧
  rows (opposite J.part) (keepOrdinary X) = J.V

lemma center : J.part J.z.1 = true := least_self _ _

variable {J}

lemma hit.part_eq (h : J.hit X) : J.part = leastRows (keepOrdinary X) J.z.1 := by
  apply least_same
  intro w
  rw [normal,← h.1,← h.2]
  exact rows_union _ _ _

lemma hit.sep (h : J.hit X) : separatedRows J.part (keepOrdinary X) := by
  rw [h.part_eq]
  exact least_sep _ _

end GapTag

end Competition

end TetrominoDeposition.Cell
