/-
Le Chen. Count errors relative to the two standard deviation scales. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.FixedVariances.Target

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring.FixedVariances

lemma mean_square (L : ℕ) (W : ℝ) :
    (W / Real.sqrt (L:ℝ))^2 = W^2 / (L:ℝ) := by
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg L)]

variable {L : ℕ} {B : ℝ → ℝ} {T t ε : ℝ}

lemma late_square (he : (B T)^2 = (L:ℝ)) (hr : 0 ≤ t / T) :
    (B T * Real.sqrt (t/T))^2 = (L:ℝ)*t/T := by
  rw [mul_pow, he, Real.sq_sqrt hr, mul_div_assoc]

variable [NeZero L]

lemma early_error (ht : 0 ≤ t) (hb : 0 < B t) (hw : (B t)^2 ≤ (L:ℝ))
    (hs : Real.sqrt t / (B t)^2 ≤ ε) :
    Real.sqrt (t / L) ≤ ε * B t ∧
      Real.sqrt (t / L) ≤ ε * ((B t)^2 / Real.sqrt L) := by
  have hl : (0:ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hε := (div_nonneg (Real.sqrt_nonneg t) (sq_nonneg (B t))).trans hs
  have h := (div_le_iff₀ (pow_pos hb 2)).mp hs
  have hu := Real.sqrt_le_sqrt hw
  rw [Real.sqrt_sq hb.le] at hu
  constructor
  · rw [Real.sqrt_div ht, div_le_iff₀ (Real.sqrt_pos.mpr hl), mul_assoc]
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hε)
    rw [sq]
    exact mul_le_mul_of_nonneg_left hu hb.le
  · rw [Real.sqrt_div ht, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h (Real.sqrt_nonneg _)

lemma late_error (ht : 0 ≤ t) (hT : 0 < T) (ha : 0 < B T)
    (he : (B T)^2 = (L:ℝ)) (hs : Real.sqrt T / L ≤ ε) :
    Real.sqrt (t / L) ≤ ε * (B T * Real.sqrt (t/T)) := by
  have hl : (0:ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have he' : Real.sqrt (L:ℝ) = B T := by rw [← he, Real.sqrt_sq ha.le]
  rw [Real.sqrt_div ht, div_le_iff₀ (Real.sqrt_pos.mpr hl), he', mul_assoc ε,
    mul_right_comm (B T), ← sq, he, ← mul_assoc ε]
  calc
    Real.sqrt t = Real.sqrt T * Real.sqrt (t/T) := by
      rw [← Real.sqrt_mul hT.le, mul_div_cancel₀ _ hT.ne']
    _ ≤ ε * L * Real.sqrt (t/T) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hl).mp hs) (Real.sqrt_nonneg _)

end TetrominoDeposition.Ring.FixedVariances
