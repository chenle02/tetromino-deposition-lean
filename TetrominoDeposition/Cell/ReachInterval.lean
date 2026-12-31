/-
Le Chen. Reach of one-cell paths on the line. Book, Chapters 13 and 14. Directions refer to
motion backwards from the output.
-/
module

public import TetrominoDeposition.Cell.ReachExchange

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {n : Counts} {b : Bits} {s r t : Time} {x y z : ℤ} {k : ℕ}

lemma right_spec (hn : good n) (hst : s ≤ t) :
    canReach n b s t (y+k) y ↔ k ≤ outward true n b s t y := by
  simp only [outward,ite_true]
  apply extent_spec (e:=fun j => canReach n b s t (y+j) y)
  · simpa using stay_reaches hn b hst y
  · intro j h
    by_cases he : j = 0
    · simpa [he] using stay_reaches hn b hst y
    exact (reach_cross hn hst h (by omega) (by omega)).1
  · obtain ⟨a,ha⟩ := (starts_finite (b:=marks b) (y:=y) hn hst).bddAbove
    refine ⟨(a-y).toNat,fun h => ?_⟩
    have hle : y+(((a-y).toNat+1:ℕ):ℤ) ≤ a := ha h
    omega

lemma left_spec (hn : good n) (hst : s ≤ t) :
    canReach n b s t (y-k) y ↔ k ≤ outward false n b s t y := by
  simp only [outward,Bool.false_eq_true,ite_false]
  apply extent_spec (e:=fun j => canReach n b s t (y-j) y)
  · simpa using stay_reaches hn b hst y
  · intro j h
    by_cases he : j = 0
    · simpa [he] using stay_reaches hn b hst y
    exact reach_cross_left hn hst h (by omega) (by omega)
  · obtain ⟨a,ha⟩ := (starts_finite (b:=marks b) (y:=y) hn hst).bddBelow
    refine ⟨(y-a).toNat,fun h => ?_⟩
    have hle : a ≤ y-(((y-a).toNat+1:ℕ):ℤ) := ha h
    omega

lemma reach_interval (hn : good n) (hst : s ≤ t) :
    canReach n b s t x y ↔
      y - outward false n b s t y ≤ x ∧ x ≤ y + outward true n b s t y := by
  rcases le_total x y with hl | hr
  · have he := left_spec (b:=b) (k:=(y-x).toNat) (y:=y) hn hst
    rw [show y-((y-x).toNat:ℤ) = x by omega] at he
    rw [he]
    omega
  · have he := right_spec (b:=b) (k:=(x-y).toNat) (y:=y) hn hst
    rw [show y+((x-y).toNat:ℤ) = x by omega] at he
    rw [he]
    omega

end TetrominoDeposition.Cell
