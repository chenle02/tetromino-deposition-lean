/-
Le Chen. Common maximizing initial sites and the first change. Book, Chapters 13, 14 and 15.
For the comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by
Scott Armstrong. -/
module

public import TetrominoDeposition.Cell.DistantRows
public import TetrominoDeposition.Cell.CommonTurnClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {Y : Pair} {Z : Board} {h f : Profile ℝ} {y i j k : ℤ} {u a : ℝ}
  {P A B Q C D : List Letter} {z w : Letter} {p : ℤ → Bool}

def tiePrice (y : ℤ) (u : ℝ) (A : List Letter) : ℝ :=
  let H := A.foldr readRow (fun j => u*(j:ℝ))
  H 0 - H y

def byCut (z : Letter) (k : ℤ) : Prop := z.1 = k ∨ z.1 = k+1

lemma turns.old (hy : 1 ≤ y) (g : turns y u A z B) :
    byCut z (ordinaryRun y (tiePrice y u (A ++ z::B)) A).cut := by
  rcases z with ⟨i,e⟩
  let H := (A ++ (i,e)::B).foldr readRow (fun j => u*(j:ℝ))
  let b := H 0 - H y + u*y
  have hg : turns y u (keepOrdinary (liftWord A)) (i,e) (keepOrdinary (liftWord B)) := by
    simpa only [lift_keep] using g
  have ht := physical_contact hy hg b
  dsimp only at ht
  rw [lift_keep,lift_keep] at ht
  have he : H y - u*y + b = H 0 := by dsimp only [b]; ring
  have hc := (ht he.ge (he.trans_lt (lt_add_one _))).2.1
  rw [runPair,show b - u*y = tiePrice y u (A ++ (i,e)::B) from add_sub_cancel_right _ _] at hc
  exact hc

lemma distant.before (g : distant z w) (Z : Board)
    (hb : byCut z (nextCut Z k w.1 w.2)) : byCut z k := by
  unfold byCut at *
  unfold distant at g
  unfold nextCut at hb
  split_ifs at hb <;> omega

lemma distant.exclusive (g : distant z w) (hz : byCut z k) (hw : byCut w k) : False := by
  unfold distant at g
  unfold byCut at *
  omega

lemma turns.old_second (hy : 1 ≤ y) (g : distant z w) (h : turns y u (A ++ [w]) z B) :
    byCut z (ordinaryRun y (tiePrice y u (A ++ w::z::B)) A).cut := by
  have hh := h.old hy
  rw [List.append_assoc,List.singleton_append,ordinary_last] at hh
  exact g.before _ hh

lemma distant.tie (g : distant z w) (A B : List Letter) (y : ℤ) (u : ℝ) :
    tiePrice y u (A ++ z::w::B) = tiePrice y u (A ++ w::z::B) := by
  simp only [tiePrice,List.foldr_append,List.foldr_cons,g.read]

end Competition

end TetrominoDeposition.Cell
