/-
Le Chen. Reach of one-cell paths on the line. Book, Chapters 13 and 14. Directions refer to
motion backwards from the output.
-/
module

public import TetrominoDeposition.Cell.StickyAdvance

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {n : Counts} {b : Bits} {s r t : Time} {x y z : ℤ} {k : ℕ}

lemma reaches_right_iff (hn : good n) (hst : s ≤ t) (k : ℕ) (y : ℤ) :
    canReach n b s t (y+k) y ↔ stair (fieldOf n b) s k (fun j => y+j) t := by
  induction k generalizing t y with
  | zero => simp only [Nat.cast_zero,add_zero,stair,iff_true]; exact stay_reaches hn b hst _
  | succ k ih =>
    rw [right_iff_move hn hst (by omega),stair]
    apply exists_congr
    intro q
    have he := ih q.property.1.le (y+1)
    rw [show y+((k+1:ℕ):ℤ) = y+1+k by omega,he]
    simp only [comp_def,Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero,
      add_assoc,add_comm (1:ℤ)]
    rfl

lemma reaches_right_ae (h : MarkedClocks α P N B) (hst : s ≤ t) (k : ℕ) (y : ℤ) :
    (fun ω => outward true (N ω) (B ω) s t y) ⁻¹' Ici k =ᵐ[P]
      orderEvent N B s k (fun j => y+j) t := by
  filter_upwards [search_event h.1] with ω hw
  exact ((right_spec (b:=B ω) (y:=y) (k:=k) hw.1 hst).symm.trans
    (reaches_right_iff hw.1 hst k y))

lemma outward_reflect (n : Counts) (b : Bits) (s t : Time) (y : ℤ) :
    outward false n b s t y = outward true (reflectCounts n) (reflectBits b) s t (-y) := by
  unfold outward
  apply congrArg extent
  funext k
  simp only [Bool.false_eq_true,ite_false,ite_true,reflect_passage,neg_neg]
  rw [show -(-y+(k:ℤ)) = y-k by omega]

end TetrominoDeposition.Cell
