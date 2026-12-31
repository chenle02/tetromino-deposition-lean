/-
Le Chen. Summing the gains over a deterministic time grid. Book, Chapters 13 and 14. For the
comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by Scott
Armstrong. -/
module

public import TetrominoDeposition.Cell.GridFailure
public import TetrominoDeposition.Cell.GridLog

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {n : Counts} {s t T : Time} {j : ℤ} {r k : ℕ}

lemma log_failure (h : Clocks P N) (hT : 2 ≤ T) {A M : ℝ} (ha : 0 < A) (hm : 0 < M)
    (hr : (r:ℝ) ≤ A*T) :
    P.real {ω | ¬ smallWindows (N ω) T r (20*pairBudget M T)} ≤
      (6*(2*A+1)) * (T:ℝ)^(-M) := by
  have ht : 2 ≤ (T:ℝ) := by exact_mod_cast hT
  have hp : 0 < (T:ℝ) := by linarith
  obtain ⟨hk,_,hb⟩ := control_numbers ht hm
  have hn : (⌈(T:ℝ)⌉₊:ℝ) ≤ 2*T := by linarith [Nat.ceil_lt_add_one (show 0 ≤ (T:ℝ) from T.2)]
  have hw : (2*r+1:ℝ) ≤ (2*A+1)*T := by linarith
  refine (grid_failure h hT hk r).trans ?_
  calc
    _ ≤ 2*(T:ℝ) * ((2*A+1)*T * (3*((T:ℝ)^(-M) / (T:ℝ)^2))) := by
      gcongr
    _ = _ := by field_simp; ring

end Competition

end TetrominoDeposition.Cell
