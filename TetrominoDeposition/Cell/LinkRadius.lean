/-
Le Chen. The last tracking phase and the connection to a prescribed site. Book, Chapter 14.
Physical units, fixed positive fraction.
-/
module

public import TetrominoDeposition.Cell.ThousandthPowers

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C : ℝ}

lemma link_radius (ht : 1 ≤ T) (hl : tp T 420 ≤ X)
    (hu : tp T (-4) ≤ 1/13) (hg : 12*tp T 409 ≤ tp T 411)
    (hh : 2*tp T 411 ≤ tp T 420) :
    2*tp T 411 ≤ X ∧ 1 ≤ tp T (-4)*X ∧
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ 12*tp T (-4)*X*r ≤ tp T 411 ∧
      12*tp T (-4)*tp T 411/r ≤ 24*tp T (-6)*((1-tp T (-4))*X) := by
  have hp := tp_pos ht (-4)
  have hx := (tp_pos ht 420).trans_le hl
  have hr := tp_pos ht 413
  refine ⟨hh.trans hl,?_,tp T 413/X,div_pos hr hx,div_le_one_of_le₀
    ((tp_mono ht (by norm_num : (413:ℝ) ≤ 420)).trans hl) hx.le,?_,?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hl hp.le)
    rw [tp_mul ht]
    exact one_le_tp ht (by norm_num)
  · rw [mul_assoc, mul_div_cancel₀ _ hx.ne',mul_assoc,tp_mul ht]
    norm_num
    exact hg
  rw [div_le_iff₀ (div_pos hr hx),mul_assoc (24*_) _ _,mul_assoc (1-_) _ _,
    mul_div_cancel₀ _ hx.ne']
  have hh' : 12*tp T (-4)*tp T 411 = 24*tp T (-6)*((1/2)*tp T 413) := by
    rw [mul_assoc 12,tp_mul ht,show 24*tp T (-6)*(1/2*tp T 413) =
      12*(tp T (-6)*tp T 413) by ring,tp_mul ht]
    norm_num
  rw [hh']
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by linarith) hr.le)
    (mul_nonneg (by norm_num) (tp_pos ht _).le)

end Chord

end TetrominoDeposition.Cell
