/-
Le Chen. The cuts of (t, t+s] into blocks of duration at most T. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.LateUpper.Slices

@[expose] public section
noncomputable section

open scoped NNReal

namespace TetrominoDeposition.Ring.LateUpper

open Graphical

/-- The j-th cut: t + min(jT, s). -/
def cut (t : Time) (T s : ℝ) (j : ℕ) : Time := t + Real.toNNReal (min (j * T) s)

variable {t : Time} {T s : ℝ}

lemma cut_mono (hT : 0 ≤ T) : Monotone (cut t T s) := by
  intro i j hij
  unfold cut
  gcongr

lemma cut_zero (hs : 0 ≤ s) : cut t T s 0 = t := by
  simp [cut, min_eq_left hs]

lemma cut_last (hT : 0 < T) : cut t T s ⌈s / T⌉₊ = t + Real.toNNReal s := by
  unfold cut
  congr 2
  refine min_eq_right ?_
  have := Nat.le_ceil (s / T)
  rwa [div_le_iff₀ hT] at this

lemma cut_coe (hT : 0 ≤ T) (hs : 0 ≤ s) (j : ℕ) :
    ((cut t T s j : Time) : ℝ) = t + min (j * T) s := by
  simp only [cut, NNReal.coe_add]
  rw [Real.coe_toNNReal _ (le_min (mul_nonneg (Nat.cast_nonneg _) hT) hs)]

lemma cut_gap (hT : 0 ≤ T) (hs : 0 ≤ s) (j : ℕ) :
    ((cut t T s (j + 1) : Time) : ℝ) - cut t T s j ≤ T := by
  rw [cut_coe hT hs, cut_coe hT hs]
  push_cast
  rcases le_total ((j : ℝ) * T + T) s with h | h
  · rw [add_mul, one_mul, min_eq_left h, min_eq_left (by linarith)]; linarith
  · rw [add_mul, one_mul, min_eq_right h]
    have := min_le_left ((j : ℝ) * T) s
    have := min_le_right ((j : ℝ) * T) s
    rcases le_total ((j : ℝ) * T) s with h' | h'
    · rw [min_eq_left h']; linarith
    · rw [min_eq_right h']; linarith

lemma blocks_pos (hT : 0 < T) (hsT : T ≤ s) : 0 < ⌈s / T⌉₊ :=
  Nat.ceil_pos.2 (div_pos (lt_of_lt_of_le hT hsT) hT)

lemma blocks_le (hT : 0 < T) (hsT : T ≤ s) : (⌈s / T⌉₊ : ℝ) ≤ 2 * (s / T) := by
  have h1 : 1 ≤ s / T := by rw [le_div_iff₀ hT]; linarith
  have := Nat.ceil_lt_add_one (show 0 ≤ s / T by linarith)
  linarith

end TetrominoDeposition.Ring.LateUpper
