/-
Le Chen. The last tracking phase and the connection to a prescribed site. Book, Chapter 14.
Physical units, fixed positive fraction.
-/
module

public import TetrominoDeposition.Cell.ThousandthPowers
public import TetrominoDeposition.Cell.LinkSchedule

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

lemma link_decay (ht : 1 ≤ T) (hlog : Real.log T ≤ tp T 1)
    (hθ : tp T (-4) ≤ 1/13) (hs : (t:ℝ) ≤ tp T 801) :
    (linkTime (tp T (-4)) t ⌈tp T 5⌉₊ : ℝ) ≤ tp T 420 := by
  let n := ⌈tp T 5⌉₊
  have hn : 0 < (n:ℝ) := (tp_pos ht 5).trans_le (Nat.le_ceil _)
  have he : Real.log T ≤ (n:ℝ)*tp T (-4) :=
    hlog.trans (le_trans (le_of_eq (by rw [tp_mul ht]; norm_num : tp T 1 = tp T 5*tp T (-4)))
      (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (tp_pos ht _).le))
  have hd := Real.one_sub_div_pow_le_exp_neg
    (mul_le_of_le_one_right hn.le (show tp T (-4) ≤ 1 by linarith))
  rw [mul_div_cancel_left₀ _ hn.ne'] at hd
  have hu : (1-tp T (-4))^n ≤ T⁻¹ := by
    refine hd.trans ((Real.exp_le_exp.mpr (neg_le_neg he)).trans_eq ?_)
    rw [Real.exp_neg,Real.exp_log (zero_lt_one.trans_le ht)]
  have hm : (t:ℝ) ≤ T := hs.trans ((tp_mono ht (by norm_num : (801:ℝ) ≤ 1000)).trans_eq
    (by norm_num [tp]))
  rw [link_time_real hθ]
  exact (mul_le_mul hu hm t.2 (by positivity)).trans
    ((inv_mul_cancel₀ (zero_lt_one.trans_le ht).ne').trans_le (one_le_tp ht (by norm_num)))

lemma log_below_tp : ∀ᶠ T : ℝ in atTop, Real.log T ≤ tp T 1 := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (isLittleO_log_rpow_atTop (by norm_num : 0 < (1:ℝ)/1000)).eventuallyLE] with T ht h
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg ht),
    abs_of_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le ht) _)] at h
  exact h

end Chord

end TetrominoDeposition.Cell
