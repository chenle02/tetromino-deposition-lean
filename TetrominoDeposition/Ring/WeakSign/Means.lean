/-
Le Chen. The flat means inherit both comparisons at every duration. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.WeakSign.Clocks
public import TetrominoDeposition.Ring.WeakSign.Integrals
public import TetrominoDeposition.Ring.WeakSign.RingTail
public import TetrominoDeposition.Ring.WeakSign.Line

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.WeakSign

open Graphical Lift

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {B : Ω → Cell.Bits} {L : ℕ} [NeZero L]

lemma column_tail (hL : 3 ≤ L) (P : Measure Ω) (N : Ω → Counts) (B : Ω → Cell.Bits)
    (t : Time) (a : ℝ) :
    P {ω | a < column L N B t ω} = P {ω | onRing L t ([0],0,0) a (N ω) (B ω)} :=
  measure_congr (Eventually.of_forall fun ω => (ring_tail hL (N ω) (B ω) t a).symm)

lemma mean_double (h : MarkedClocks α P N B) (hL : 3 ≤ L) (t : Time) :
    (∫ ω, column L N B t ω ∂P) ≤ ∫ ω, column (2*L) N B t ω ∂P := by
  have hd : 3 ≤ 2*L := by omega
  refine mean_le_of_tails (column_integrable h hL t) (column_integrable h hd t)
    (.of_forall fun ω => height_nonneg hL (N ω) (B ω) t)
    (.of_forall fun ω => height_nonneg hd (N ω) (B ω) t) ?_
  intro a
  rw [column_tail hL,column_tail hd]
  exact double_le hL h le_rfl [0] t a 0

lemma mean_line (h : MarkedClocks α P N B) (hα : 0 < (α : ℝ)) (hL : 3 ≤ L) (t : Time) :
    (∫ ω, column L N B t ω ∂P) ≤
      ∫ ω, Cell.scoreFromZero N (Cell.marks ∘ B) .output 0 0 t ω ∂P := by
  refine mean_le_of_tails (column_integrable h hL t) (line_integrable h t)
    (.of_forall fun ω => height_nonneg hL (N ω) (B ω) t) (line_nonneg h t) ?_
  intro a
  rw [column_tail hL]
  have hb := ((comparison α hα).2 Ω P N B h L hL [0] t
    (a - Cell.velocity P N (Cell.marks ∘ B) 0 * (t : ℝ)) 0 0 le_rfl).2.2.2.2
  simp only [sub_add_cancel] at hb
  refine hb.trans (le_of_eq (measure_congr ?_))
  filter_upwards [(depth_and_good h.1).2] with ω hn
  exact line_tail hn t a

end TetrominoDeposition.Ring.WeakSign
