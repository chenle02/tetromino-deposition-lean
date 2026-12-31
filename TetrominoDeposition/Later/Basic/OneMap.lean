/-
Le Chen. L:one-map, Book, Chapter 2.
-/
module

public import TetrominoDeposition.Later.Basic.Target
import TetrominoDeposition.Ring.Dynamics

@[expose] public section
set_option autoImplicit false

namespace TetrominoDeposition.Later.Basic

open _root_.TetrominoDeposition.Ring

/-- Apply the word comparison to one letter, first at zero offset
and then in both directions at the input sup distance. -/
theorem oneMap : OneMap := by
  intro L _ _ a ha
  have hw : Fits [a] := by
    intro b hb
    rw [List.mem_singleton.mp hb]
    exact ha
  refine ⟨?_, run_shift hw, ?_, physical_row a ha, off_foot a⟩
  · intro h k hk x
    have hx := run_compare hw h k 0 (fun y => by rw [add_zero]; exact hk y) x
    rw [add_zero] at hx
    exact hx
  · intro h k
    have hd (y : ZMod L) : |h y - k y| ≤ ‖h - k‖ := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (h - k) y
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun x => ?_
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
    exact ⟨run_compare hw h k _ (fun y => sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (hd y)).1) x,
      run_compare hw k h _ (fun y => sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (hd y)).2) x⟩

end TetrominoDeposition.Later.Basic
