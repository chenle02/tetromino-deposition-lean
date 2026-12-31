/-
Le Chen. L:full-gain. Moments of the height lost through consecutive misses of one site. Book,
Chapter 7.
-/
module

public import TetrominoDeposition.FiniteRing.FullGainTarget
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter
open scoped Topology

namespace TetrominoDeposition.FiniteRing.Gain

/-- A miss adds h to the deficit and a hit resets it to zero.
The initial conditions affect only terms in qⁿ and n qⁿ. -/
lemma moments {p h : ℝ} (hp : 0 < p) (hp' : p ≤ 1) {A B : ℕ → ℝ}
    (hA : ∀ n, A (n+1) = (1-p) * (A n + h))
    (hB : ∀ n, B (n+1) = (1-p) * (B n + 2*h*A n + h^2)) :
    Tendsto A atTop (𝓝 ((1-p)*h/p)) ∧
      Tendsto (fun n => B n - A n ^ 2) atTop (𝓝 (h ^ 2 * (1 - p) / p ^ 2)) := by
  let q := 1 - p
  let a := q * h / p
  let b := h ^ 2 * q / p ^ 2 + a ^ 2
  have ha : q * (a + h) = a := by
    dsimp [a, q]
    field_simp
    ring
  have hb : q * (b + 2*h*a + h^2) = b := by
    dsimp [b, a, q]
    field_simp
    ring
  change ∀ n, A (n+1) = q * (A n + h) at hA
  change ∀ n, B (n+1) = q * (B n + 2*h*A n + h^2) at hB
  have form (n : ℕ) :
      A n = a + (A 0 - a) * q^n ∧
      B n = b + (B 0 - b) * q^n + 2*h*(A 0 - a) * (n * q^n) := by
    induction n with
    | zero =>
      simp only [pow_zero, Nat.cast_zero]
      constructor <;> ring
    | succ n ih =>
      rw [hA, hB, ih.1, ih.2, Nat.cast_succ, pow_succ q n]
      exact ⟨by linear_combination ha, by linear_combination hb⟩
  have hq : 0 ≤ q := sub_nonneg.mpr hp'
  have hq' : q < 1 := sub_lt_self _ hp
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one hq hq'
  have u := tendsto_self_mul_const_pow_of_lt_one hq hq'
  have ta : Tendsto A atTop (𝓝 a) := by
    rw [show A = fun n => a + (A 0 - a) * q^n from funext fun n => (form n).1]
    simpa only [mul_zero, add_zero] using (t.const_mul (A 0 - a)).const_add a
  have tb : Tendsto B atTop (𝓝 b) := by
    rw [show B = fun n : ℕ => b + (B 0 - b) * q^n + 2*h*(A 0 - a) * (n * q^n)
          from funext fun n => (form n).2]
    simpa only [mul_zero, add_zero] using
      (((t.const_mul (B 0 - b)).const_add b).add (u.const_mul (2*h*(A 0 - a))))
  exact ⟨ta, by simpa only [b, add_sub_cancel_right] using tb.sub (ta.pow 2)⟩

end TetrominoDeposition.FiniteRing.Gain
