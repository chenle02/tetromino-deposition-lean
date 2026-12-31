/-
Le Chen. Complete blocks on an arbitrary marked window. Book L:rc-late, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.LateLower.Target
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Late

open Graphical

def cut (t : Time) (T : ℝ) (i : ℕ) : Time := t + i * T.toNNReal

lemma cut_mono (t : Time) (T : ℝ) : Monotone (cut t T) :=
  fun _ _ h => add_le_add_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr h) (by positivity)) _

lemma cut_start (t : Time) (T : ℝ) (i : ℕ) : t ≤ cut t T i :=
  le_add_of_nonneg_right (by positivity)

lemma cut_length (t : Time) {T : ℝ} (hT : 0 < T) (i : ℕ) :
    (cut t T (i+1) : ℝ) - cut t T i = T := by
  simp only [cut,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_natCast,Real.coe_toNNReal T hT.le]
  push_cast
  ring

lemma cut_end {t u : Time} (htu : t ≤ u) {T : ℝ} (hT : 0 < T) {i : ℕ}
    (hi : i ∈ Finset.range ⌊((u:ℝ)-t)/T⌋₊) : cut t T (i+1) ≤ u := by
  have hs : 0 ≤ (u:ℝ)-t := sub_nonneg.mpr (NNReal.coe_le_coe.mpr htu)
  have hn := (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_of_lt (Finset.mem_range.mp hi))
  have hb := (le_div_iff₀ hT).mp (hn.trans (Nat.floor_le (div_nonneg hs hT.le)))
  apply NNReal.coe_le_coe.mp
  simp only [cut,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_natCast,Real.coe_toNNReal T hT.le]
  exact add_le_of_le_sub_left hb

lemma floor_half {s T : ℝ} (hT : 0 < T) (hs : T ≤ s) :
    (s/T)/2 ≤ (⌊s/T⌋₊:ℝ) := by
  have hn : (1:ℝ) ≤ ⌊s/T⌋₊ := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.floor_pos.mpr ((one_le_div hT).2 hs)))
  linarith only [Nat.lt_floor_add_one (s/T),hn]

end TetrominoDeposition.Ring.Late
