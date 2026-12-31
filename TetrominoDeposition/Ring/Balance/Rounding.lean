/-
Le Chen. Rounding the number of intervals without losing either scale. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Balance.Target

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace TetrominoDeposition.Ring.Balance

lemma rounds {ρ : ℝ} (hρ : 1 ≤ ρ) {d : ℕ} (hd : ρ^2 ≤ (d : ℝ)) :
    let m := ⌈ρ ^ (3/2 : ℝ)⌉₊
    1 ≤ m ∧ m ≤ d ∧ ρ ≤ m ∧
      ρ * Real.sqrt ρ ≤ m ∧ (m : ℝ) ≤ 2 * ρ * Real.sqrt ρ := by
  have hp : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ
  have hs : 1 ≤ Real.sqrt ρ := Real.le_sqrt_of_sq_le (by simpa using hρ)
  have hu : Real.sqrt ρ ≤ ρ := (Real.sqrt_le_left hp.le).mpr (by nlinarith)
  have he : ρ ^ (3/2 : ℝ) = ρ * Real.sqrt ρ := by
    rw [Real.sqrt_eq_rpow, show (3/2 : ℝ) = 1 + 1/2 by norm_num,
      Real.rpow_add hp, Real.rpow_one]
  rw [he]
  let m := ⌈ρ * Real.sqrt ρ⌉₊
  have hl : ρ ≤ ρ * Real.sqrt ρ := le_mul_of_one_le_right hp.le hs
  have hm : ρ * Real.sqrt ρ ≤ (m : ℝ) := Nat.le_ceil _
  refine ⟨?_, Nat.ceil_le.mpr ?_, hl.trans hm, hm, ?_⟩
  · exact_mod_cast hρ.trans (hl.trans hm)
  · exact le_trans (mul_le_mul_of_nonneg_left hu hp.le) (by rw [← sq]; exact hd)
  · have ht : (m : ℝ) < ρ * Real.sqrt ρ + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [ht, hρ.trans hl]

lemma paid {w A ρ m L : ℝ} (hw : 0 < w) (ha : 0 < A) (hm : 0 < m)
    (he : ρ = A / w) (hL : L / w^2 = ρ^2)
    (hl : ρ * Real.sqrt ρ ≤ m) (hu : m ≤ 2 * ρ * Real.sqrt ρ) :
    Real.sqrt ρ ≤ m * w / A ∧ Real.sqrt ρ / 2 ≤ L / (m * w^2) := by
  have hp : 0 < ρ := he.symm ▸ (by positivity : 0 < A / w)
  constructor
  · rw [show m*w/A = m/ρ by rw [he]; field_simp]
    exact (le_div_iff₀ hp).mpr (by rwa [mul_comm])
  · rw [mul_comm m, ← div_div, hL]
    apply (le_div_iff₀ hm).mpr
    calc
      _ ≤ Real.sqrt ρ / 2 * (2 * ρ * Real.sqrt ρ) :=
        mul_le_mul_of_nonneg_left hu (by positivity)
      _ = ρ * (Real.sqrt ρ)^2 := by ring
      _ = ρ^2 := by rw [Real.sq_sqrt hp.le, sq]

end TetrominoDeposition.Ring.Balance
