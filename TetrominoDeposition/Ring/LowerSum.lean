/-
Le Chen. Summing the local lower bounds for long counts. Book, Chapter 6.
-/
module

public import TetrominoDeposition.Ring.LowerLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring

/-- Each reciprocal term bounds the corresponding logarithmic increment.
The rounded final index therefore gives at least the desired logarithm. -/
lemma lower_sum {L : ℕ} [NeZero L] (hL : 2048 ≤ L) :
    (L : ℝ) * (Real.log (1 + (L : ℝ)) / 32768) ≤
      ∑ i ∈ Finset.range ((L^2+4095)/4096), 1 / (4 * radiusBound L i) := by
  let m := (L^2+4095)/4096
  have hl : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hb := radiusBase_pos L
  have hr (i : ℕ) : 0 < radiusBound L i := by unfold radiusBound; positivity
  have hstep (i : ℕ) : (L : ℝ)/2304 *
      (Real.log (radiusBound L (i+1)) - Real.log (radiusBound L i)) ≤
        1 / (4 * radiusBound L i) := by
    have hi := hr i
    have he : radiusBound L (i+1) = radiusBound L i + 576 / (L : ℝ) := by
      unfold radiusBound
      rw [Nat.cast_add, Nat.cast_one]
      ring
    rw [← Real.log_div (hr (i+1)).ne' hi.ne']
    refine (mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (hr (i+1)) hi))
      (by positivity : 0 ≤ (L : ℝ)/2304)).trans_eq ?_
    rw [he, add_div, div_self hi.ne', add_sub_cancel_left]
    field_simp
    ring
  have hm : (L : ℝ)^2 ≤ (m : ℝ)*4096 := by
    have hd : L^2+4095 < m*4096+4096 := Nat.lt_div_mul_add (by decide : 0 < 4096)
    exact_mod_cast (show L^2 ≤ m*4096 by omega)
  have he : 1 + 576 * (L : ℝ) / (4096 * radiusBase L) ≤ radiusBound L m / radiusBase L := by
    rw [radiusBound, add_div, div_self hb.ne', ← div_div]
    refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hb.le)
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4096) hl]
    linarith only [hm]
  have ht := Real.log_le_log (by positivity) he
  rw [Real.log_div (hr m).ne' hb.ne'] at ht
  have hz : radiusBound L 0 = radiusBase L := by simp [radiusBound]
  calc
    _ ≤ (L : ℝ) * ((Real.log (radiusBound L m) - Real.log (radiusBase L)) / 2304) :=
      mul_le_mul_of_nonneg_left ((lower_log_large hL).trans
        (div_le_div_of_nonneg_right ht (by norm_num))) hl.le
    _ = ∑ i ∈ Finset.range m, (L : ℝ)/2304 *
          (Real.log (radiusBound L (i+1)) - Real.log (radiusBound L i)) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun i => Real.log (radiusBound L i)) m, hz]
      ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => hstep i

end TetrominoDeposition.Ring
