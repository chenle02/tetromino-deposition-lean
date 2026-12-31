/-
Le Chen. Summing the gains over a deterministic time grid. Book, Chapters 13 and 14. For the
comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by Scott
Armstrong. -/
module

public import TetrominoDeposition.Cell.LogPayment
public import TetrominoDeposition.Cell.LogFailure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Competition

universe v

theorem gridControl : GridControl.{v} := by
  intro A M ha hm
  let D := 20*(pairScale M + 1)
  have hd : 0 < D := by unfold D pairScale; positivity
  refine ⟨Real.exp (-1)/(4*(D+2)^2), max D (6*(2*A+1)), by positivity,
    lt_max_of_lt_left hd,?_⟩
  intro T hT l
  have ht : 2 ≤ (T:ℝ) := by exact_mod_cast hT
  have hl : 1 ≤ l := slice_log ht
  have hb : ((20*pairBudget M T:ℕ):ℝ) ≤ D*l := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_left (control_numbers ht hm).2.1
      (by norm_num : (0:ℝ) ≤ 20)).trans_eq (mul_assoc ..).symm
  refine ⟨20*pairBudget M T,hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (by linarith)),log_payment hl hd hb hT,?_⟩
  intro r hr Ω _ P _ N h
  exact (log_failure (M:=M) h hT ha hm hr).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end TetrominoDeposition.Cell
