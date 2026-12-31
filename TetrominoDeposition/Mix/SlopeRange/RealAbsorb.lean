/-
Real-exponent polynomial absorption `(1 + x)^C * exp (-(b' * x))` into a pure exponential,
bridging `LocalCover`-style `(1 + S)^C` prefactors (real `rpow` exponent `C`) to
`one_add_pow_mul_exp_le`, and the sure-event `univ` local test used at small scales.
-/
module

public import TetrominoDeposition.Mix.SlopeRange.ExpAbsorb
public import TetrominoDeposition.Cell.LocalCoverTarget

@[expose] public section
noncomputable section

open MeasureTheory Set
open Real

namespace TetrominoDeposition.Mix.SlopeRange

open Cell Cell.SpatialTest

lemma rpow_mul_exp_absorb {C_real b' : ℝ} (hb' : 0 < b') :
    ∃ C' c' : ℝ, 0 < C' ∧ 0 < c' ∧ ∀ x : ℝ, 0 ≤ x →
      (1 + x) ^ C_real * Real.exp (-(b' * x)) ≤ C' * Real.exp (-(c' * x)) := by
  obtain ⟨C', c', hC', hc', h⟩ := one_add_pow_mul_exp_le (q := ⌈C_real⌉₊) hb'
  refine ⟨C', c', hC', hc', fun x hx => ?_⟩
  have hx1 : (1 : ℝ) ≤ 1 + x := by linarith
  have hrp : (1 + x) ^ C_real ≤ (1 + x) ^ (⌈C_real⌉₊ : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (Nat.le_ceil C_real)
  rw [Real.rpow_natCast] at hrp
  exact (mul_le_mul_of_nonneg_right hrp (Real.exp_pos _).le).trans (h x hx)

lemma isLocal_univ (A : Tag → Set Graphical.Time) :
    IsLocal A (Set.univ : Set ClockField) :=
  ⟨Set.univ, MeasurableSet.univ, preimage_univ.symm⟩

end TetrominoDeposition.Mix.SlopeRange
