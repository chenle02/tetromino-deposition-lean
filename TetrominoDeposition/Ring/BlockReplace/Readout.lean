/-
Le Chen. Uniform profile comparisons at one site and in the mean. Book L:rc-late, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.BlockReplace.Target
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter

namespace TetrominoDeposition.Ring.BlockReplace

variable {L : ℕ} [NeZero L] {f g : Surface L} {d : ℝ}

/-- The same additive offset works for either readout. -/
lemma readout_le_add (z : Option (ZMod L)) (h : ∀ i, f i ≤ g i + d) :
    readout z f ≤ readout z g + d := by
  cases z with
  | some i => exact h i
  | none =>
    have hl : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
    change mean f ≤ mean g + d
    calc
      mean f ≤ mean (fun i => g i + d) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) hl.le
      _ = mean g + d := by
        rw [mean,mean,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
          ZMod.card,nsmul_eq_mul,add_div,mul_div_cancel_left₀ _ hl.ne']

lemma readout_abs_sub (z : Option (ZMod L)) (h : ∀ i, |f i - g i| ≤ d) :
    |readout z f - readout z g| ≤ d := by
  rw [abs_sub_le_iff]
  constructor
  · exact sub_le_iff_le_add'.mpr (readout_le_add z fun i =>
      sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (h i)).1)
  · exact sub_le_iff_le_add'.mpr (readout_le_add z fun i =>
      sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (h i)).2)

lemma readout_abs (z : Option (ZMod L)) (h : ∀ i, |f i| ≤ d) :
    |readout z f| ≤ d := by
  have hz : readout z (0 : Surface L) = 0 := by cases z <;> simp [readout,mean]
  simpa only [hz,sub_zero] using
    readout_abs_sub (f := f) (g := 0) (d := d) z (fun i => by simpa using h i)

end TetrominoDeposition.Ring.BlockReplace
