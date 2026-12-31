/-
Le Chen. A gain at an integer tie, with a price interval for tilts. Book, Chapters 13 and 14.
For the comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by
Scott Armstrong. -/
module

public import TetrominoDeposition.Cell.TurnBudget
public import TetrominoDeposition.Cell.GridComparisonClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped ENNReal Topology Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {n : Counts} {w : List Launch} {T : Time} {r m q : ℕ}
  {u b δ c M : ℝ} {i j y : ℤ} {e : Bool} {A D : List Letter}

def deepWord (N : Ω → Counts) (T : Time) :=
  {ω | 10*(T:ℝ) < (cellSearch (N ω) 0 T 0:ℝ)}

lemma deep_price (h : Clocks P N) (T : Time) :
    P.real (deepWord N T) ≤ Real.exp (-(T:ℝ)) := by
  have he := (cell_depth (s:=0) h (bot_le : (0:Time) ≤ T) 0).2.2.2.2 1
  simp only [NNReal.coe_zero,sub_zero,one_mul] at he
  have hi := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => (Real.exp_pos _).le) he.1 (Real.exp (10*(T:ℝ)))
  apply le_of_mul_le_mul_left _ (Real.exp_pos (10*(T:ℝ)))
  refine le_trans ?_ ((hi.trans he.2).trans ?_)
  · exact mul_le_mul_of_nonneg_left (measureReal_mono fun _ g =>
      Real.exp_le_exp.mpr (le_of_lt g)) (Real.exp_pos _).le
  · rw [← Real.exp_add,Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le T.coe_nonneg]

lemma deep_meas (h : Clocks P N) (T : Time) : NullMeasurableSet (deepWord N T) P := by
  have hg : AEMeasurable (fun ω => (cellSearch (N ω) 0 T 0:ℝ)) P :=
    (cell_depth (s:=0) h (bot_le : (0:Time) ≤ T) 0).2.2.1.aemeasurable
  exact hg.nullMeasurable measurableSet_Ioi

lemma price_decay (M : ℝ) (T : Time) (hT : 2 ≤ T) :
    Real.exp (-(T:ℝ)) ≤ (⌈M⌉₊.factorial:ℝ) * (T:ℝ)^(-M) := by
  have ht : 2 ≤ (T:ℝ) := by exact_mod_cast hT
  have hp : 0 < (T:ℝ) := by linarith
  rw [Real.exp_neg,Real.rpow_neg hp.le,← div_eq_mul_inv,le_div_iff₀ (by positivity),
    mul_comm,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have hb := Real.pow_div_factorial_le_exp _ T.2 ⌈M⌉₊
  have hx := (div_le_iff₀ (by positivity : 0 < (⌈M⌉₊.factorial:ℝ))).mp hb
  rw [mul_comm]
  exact (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (T:ℝ)) (Nat.le_ceil M)).trans
    (by rw [Real.rpow_natCast]; exact hx)

end Competition

end TetrominoDeposition.Cell
