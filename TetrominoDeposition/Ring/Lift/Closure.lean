/-
Le Chen. Comparison with the line on a common class of lifted path tests. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Lift.Doubling
public import TetrominoDeposition.Ring.Lift.Limit

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Lift

open Graphical

lemma monotone_probability {S : Type*} [MeasurableSpace S] {P : Measure S}
    [IsProbabilityMeasure P] {N : S → Counts} {B : S → Cell.Bits} {α : unitInterval}
    (h : MarkedClocks α P N B) {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (I : List ℤ) (T : Time) (a c d : ℝ) (hd : 0 ≤ d) :
    Monotone (fun j : ℕ => P {ω | onRing (2^j*L) T (I,c,d) a (N ω) (B ω)}) := by
  apply monotone_nat_of_le_succ
  intro j
  have hj : 3 ≤ 2^j*L := hL.trans (Nat.le_mul_of_pos_left L (by positivity))
  simpa only [pow_succ',mul_assoc] using double_le hj h hd I T a c

/-- C:rc-lift, including the distance restriction of L:rc-split. -/
theorem comparison.{u} : Comparison.{u} := by
  intro α _
  refine ⟨Cell.bits_exist α,?_⟩
  intro S _ P _ N B h L _ hL I T b c d hd a E F
  obtain ⟨hm,ht⟩ := line_limit h L T (I,c,d) a
  have mono := monotone_probability h hL I T a c d hd
  exact ⟨fun k => ring_event h (2^k*L) T (I,c,d) a,hm,mono,ht,
    by simpa only [pow_zero,one_mul] using mono.ge_of_tendsto ht 0⟩

end TetrominoDeposition.Ring.Lift
