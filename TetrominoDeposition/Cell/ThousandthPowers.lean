/-
Le Chen. The last tracking phase and the connection to a prescribed site. Book, Chapter 14.
Physical units, fixed positive fraction.
-/
module

public import TetrominoDeposition.Cell.VelocityRunTarget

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

/-- Exponents in thousandths, all based on the initial horizon T. -/
def tp (T a : ℝ) := T^(a/1000)

lemma tp_pos (ht : 1 ≤ T) (a : ℝ) : 0 < tp T a :=
  Real.rpow_pos_of_pos (zero_lt_one.trans_le ht) _

lemma tp_mono (ht : 1 ≤ T) (hab : a ≤ b) : tp T a ≤ tp T b :=
  Real.rpow_le_rpow_of_exponent_le ht (by linarith)

lemma tp_mul (ht : 1 ≤ T) (a b : ℝ) : tp T a * tp T b = tp T (a+b) := by
  unfold tp
  rw [← Real.rpow_add (zero_lt_one.trans_le ht)]
  congr 1
  ring

@[simp] lemma tp_zero (T : ℝ) : tp T 0 = 1 := by simp [tp]

lemma one_le_tp (ht : 1 ≤ T) (ha : 0 ≤ a) : 1 ≤ tp T a :=
  (tp_zero T).symm.trans_le (tp_mono ht ha)

lemma tp_grows (ha : 0 < a) (C : ℝ) : ∀ᶠ T in atTop, C ≤ tp T a :=
  (tendsto_rpow_atTop (by positivity : 0 < a/1000)).eventually_ge_atTop C

lemma tp_absorb (hab : a < b) (C : ℝ) : ∀ᶠ T in atTop, C*tp T a ≤ tp T b := by
  filter_upwards [eventually_ge_atTop (1:ℝ),tp_grows (sub_pos.mpr hab) C] with T ht hc
  exact (mul_le_mul_of_nonneg_right hc (tp_pos ht a).le).trans_eq
    ((tp_mul ht _ _).trans (by rw [sub_add_cancel]))

lemma tp_shrink (hab : a < b) (C : ℝ) (he : 0 < e) :
    ∀ᶠ T in atTop, C*tp T a ≤ e*tp T b := by
  filter_upwards [tp_absorb hab (C/e)] with T h
  rw [div_mul_eq_mul_div,div_le_iff₀ he,mul_comm _ e] at h
  exact h

lemma tp_small (ha : a < 0) (C : ℝ) (he : 0 < e) :
    ∀ᶠ T in atTop, C*tp T a ≤ e := by
  simpa using tp_shrink ha C he

end Chord

end TetrominoDeposition.Cell
