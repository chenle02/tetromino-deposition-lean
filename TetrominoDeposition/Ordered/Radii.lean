module

public import TetrominoDeposition.Ordered.FamilyTarget
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {n r a β γ K B : ℝ} {b : ℕ}

def slope (r : ℝ) := r / (4 * Real.log 2)

lemma slope_pos (hr : 0 < r) : 0 < slope r :=
  div_pos hr (mul_pos (by norm_num) (Real.log_pos (by norm_num)))

/-- Keep both endpoints if they are dyadic. The real length differs
from the count by at most one. -/
lemma count_rounding (hn : 1 ≤ n) (hr : 0 < r) (hu : r < 1/2) :
    slope r * Real.log n - 1 ≤ dyadicCount n r ∧
    (dyadicCount n r : ℝ) ≤ slope r * Real.log n + 1 := by
  let x := (1-r/2) * Real.log n / Real.log 2
  let y := (1-r/4) * Real.log n / Real.log 2
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx : 0 ≤ x := div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg hn)) h₂.le
  have hxy : x ≤ y := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg hn)) h₂.le
  have hd : y - x = slope r * Real.log n := by
    unfold x y slope
    ring
  have hceil := Nat.ceil_lt_add_one hx
  have hfloor := Nat.lt_floor_add_one y
  have hbc : (⌈x⌉₊ : ℝ) < ((⌊y⌋₊ + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
  have hle : ⌈x⌉₊ ≤ ⌊y⌋₊ + 1 := Nat.le_of_lt_succ (by exact_mod_cast hbc)
  change _ ≤ ((⌊y⌋₊ + 1 - ⌈x⌉₊ : ℕ) : ℝ) ∧ ((⌊y⌋₊ + 1 - ⌈x⌉₊ : ℕ) : ℝ) ≤ _
  rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one, ← hd]
  constructor
  · linarith
  · linarith [Nat.floor_le (hx.trans hxy), Nat.le_ceil x]

lemma large_count (hr : 0 < r) (hu : r < 1/2) (b : ℕ) :
    ∀ᶠ n : ℝ in atTop, 10*b ≤ dyadicCount n r ∧
      slope r / 2 * Real.log n ≤ dyadicCount n r ∧
      (dyadicCount n r : ℝ) ≤ (2 * slope r) * Real.log n := by
  have h := slope_pos hr
  filter_upwards [eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop ((10*(b:ℝ)+2) / slope r))] with n hn hlog
  have hbig := (div_le_iff₀ h).mp hlog
  obtain ⟨hl, hh⟩ := count_rounding hn hr hu
  have hb : (0:ℝ) ≤ b := Nat.cast_nonneg _
  refine ⟨?_, by linarith, by linarith⟩
  have : (10:ℝ)*b ≤ dyadicCount n r := by linarith
  exact_mod_cast this

end TetrominoDeposition.Ordered
