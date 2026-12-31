/-
Le Chen. Cover an interval of sites by translates of one test interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.PathTest
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages.Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {b : ℝ} {N : ℕ} {i j y : ℤ}

/-- Round the real left endpoint of each subinterval up to the next site.
The last interval includes the far endpoint even for exact multiples. -/
lemma rise_cover (hb : 0 < b) (hw : (j:ℝ) - i ≤ N*b) (hy : y ∈ Icc i j) :
    ∃ k ∈ Finset.range (N+1), ∃ z : ℤ, |(z:ℝ)| ≤ b ∧ y = z + (i + ⌈(k:ℝ)*b⌉) := by
  let k := ⌊((y:ℝ) - i)/b⌋₊
  have hiy : (i:ℝ) ≤ y := Int.cast_le.mpr hy.1
  have hyj : (y:ℝ) ≤ j := Int.cast_le.mpr hy.2
  have hlo : (k:ℝ)*b ≤ y - (i:ℝ) :=
    (le_div_iff₀ hb).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hiy) hb.le))
  have hhi : (y:ℝ) - i < ((k:ℝ)+1)*b :=
    (div_lt_iff₀ hb).mp (Nat.lt_floor_add_one _)
  have hk : k ≤ N := by
    have h : (k:ℝ) ≤ N := le_of_mul_le_mul_right
      (hlo.trans ((sub_le_sub hyj le_rfl).trans hw)) hb
    exact_mod_cast h
  have hc : ⌈(k:ℝ)*b⌉ ≤ y-i := Int.ceil_le.mpr (by rw [Int.cast_sub]; exact hlo)
  refine ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), y - (i + ⌈(k:ℝ)*b⌉), ?_,
    (sub_add_cancel _ _).symm⟩
  have hz : (0:ℤ) ≤ y - (i + ⌈(k:ℝ)*b⌉) := by omega
  have hz' : (0:ℝ) ≤ ↑(y - (i + ⌈(k:ℝ)*b⌉)) := by exact_mod_cast hz
  rw [abs_of_nonneg hz', Int.cast_sub, Int.cast_add]
  linarith only [hhi, Int.le_ceil ((k:ℝ)*b)]

lemma score_le_rise (X : Diagram Ω) (u r : ℝ) (hy : |(y:ℝ)| ≤ b) (ω : Ω) :
    X.score 0 r u y ω - r * X.speed u ≤ X.rise u r b ω := by
  have hf : {z : ℤ | |(z:ℝ)| ≤ b}.Finite := by
    refine (finite_Icc (-⌈b⌉) ⌈b⌉).subset ?_
    intro z hz
    have h := abs_le.mp ((show |(z:ℝ)| ≤ b from hz).trans (Int.le_ceil b))
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  exact (le_max_left _ _).trans (le_csSup (hf.image _).bddAbove ⟨y,hy,rfl⟩)

end TetrominoDeposition.Ages.Diagram
