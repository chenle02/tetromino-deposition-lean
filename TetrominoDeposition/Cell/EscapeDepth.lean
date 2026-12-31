/-
Le Chen. The common speed on the line, its mean formula and its response to tilt. Book,
Chapter 4.
-/
module

public import TetrominoDeposition.Cell.OppositeEnd

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}
  {side : EndFixed} {u v ε : ℝ} {z : ℤ} {t : Time}

def deepAtZero (N : Ω → Counts) (side : EndFixed) (K m : ℕ) :=
  {ω | K*m < scoreDepth (N ω) 0 (initialWindow m) side}

lemma escape_depth (h : Clocks P N) (side : EndFixed) (K m : ℕ) :
    P.real (deepAtZero N side K m) ≤ Real.exp (-((K:ℝ) - 24 * Real.exp 1) * m) := by
  have he := (full_depth h 0 (initialWindow m) side).2.2.2.2 1
  simp only [initialWindow,NNReal.coe_natCast,NNReal.coe_zero,sub_zero,one_mul] at he
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => (Real.exp_pos _).le) he.1 (Real.exp ((K:ℝ)*m))
  apply le_of_mul_le_mul_left _ (Real.exp_pos ((K:ℝ)*m))
  refine le_trans ?_ ((hm.trans he.2).trans_eq ?_)
  · refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) (Real.exp_pos _).le
    intro ω hw
    change Real.exp _ ≤ Real.exp (scoreDepth (N ω) 0 (initialWindow m) side : ℝ)
    change K*m < scoreDepth (N ω) 0 (initialWindow m) side at hw
    exact Real.exp_le_exp.mpr (by exact_mod_cast hw.le)
  · rw [← Real.exp_add]
    congr 1
    ring

end TetrominoDeposition.Cell
