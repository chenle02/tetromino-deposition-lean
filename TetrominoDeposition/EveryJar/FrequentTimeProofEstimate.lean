/-
Le Chen. T:line-variance (c), L:jar-time.
Exponential bound on the backward grid test. A free waiting interval carries
a larger prefactor than a charged one. The full factor 24 for decisions can
be paid in both states thanks to the extra rarity of a return to free waiting.
-/
module

public import TetrominoDeposition.EveryJar.FrequentTimeProofLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

set_option autoImplicit false
open MeasureTheory Set

namespace TetrominoDeposition.EveryJar.FrequentGrid

open Graphical Cell

def factor (f : Bool) : ℝ := if f then 1 else 96

def bound (f : Bool) (a t : ℝ) : ℝ := factor f * Real.exp (96 * a - t / 2)

private lemma exp_small {x : ℝ} (hx : 0 ≤ x) (hs : x ≤ 1/10) :
    Real.exp (-x) ≤ 1 - 9/10*x := by
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp x)
    (show 0 ≤ 1 - 9/10*x by linarith))
  nlinarith [mul_le_mul_of_nonneg_left hs hx]

private lemma coefficients (f : Bool) {d : ℝ} (hd : 0 ≤ d) (hs : d ≤ 1 / 1000) :
    factor f * Real.exp (-(96 * charge f d + d)) +
      24 * (d + 96 * (d * (40 / 8192))) ≤ factor f * Real.exp (-d/2) := by
  have hl := Real.add_one_le_exp (-d/2)
  have hu := exp_small (x := 96 * charge f d + d)
    (by cases f <;> simp [charge] <;> linarith)
    (by cases f <;> simp [charge] <;> linarith)
  cases f <;> simp only [factor, charge, Bool.false_eq_true, ite_false, ite_true] at * <;>
    linarith

lemma bound_step (f : Bool) (a s d : ℝ) (hd : 0 ≤ d) (hs : d ≤ 1 / 1000) :
    bound f (a - charge f d) s * Real.exp (-d) +
      24 * (bound true a s * d + bound false a s * (d * (40 / 8192))) ≤
        bound f a (s+d) := by
  have he : bound f (a - charge f d) s * Real.exp (-d) =
      factor f * Real.exp (-(96 * charge f d + d)) * Real.exp (96 * a - s/2) := by
    rw [bound, mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [he]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right
    (coefficients f hd hs) (Real.exp_pos (96 * a - s/2)).le).trans_eq ?_)
  · rw [bound, bound, show factor true = 1 from rfl, show factor false = 96 from rfl]
    ring
  · rw [bound, mul_assoc, ← Real.exp_add]
    congr 2
    ring

private lemma bound_nonneg (f : Bool) (a s : ℝ) : 0 ≤ bound f a s := by
  cases f <;> simp only [bound, factor, Bool.false_eq_true, ite_false, ite_true] <;> positivity

private lemma bound_initial (f : Bool) {a : ℝ} (ha : 0 ≤ a) : 1 ≤ bound f a 0 := by
  have h : 1 ≤ factor f := by cases f <;> norm_num [factor]
  exact one_le_mul_of_one_le_of_one_le h (Real.one_le_exp_iff.mpr (by linarith))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]

/-- The number of mesh intervals, the output and the time budget are arbitrary.
In particular the estimate still applies to a negative residual budget. -/
theorem grid_bound (h : Inputs μ P N B) (d : Time) (hd : (d : ℝ) ≤ 1 / 1000)
    (k : ℕ) (y : ℤ) (f : Bool) (a : ℝ) :
    chance P N B (grid μ d k y f a) ≤ bound f a (tick 0 d k) := by
  induction k generalizing y f a with
  | zero =>
    rw [tick_zero, NNReal.coe_zero]
    by_cases ha : 0 ≤ a
    · exact le_trans (show chance P N B _ ≤ 1 from measureReal_le_one) (bound_initial f ha)
    · rw [grid]
      simpa [chance, ha] using bound_nonneg f a 0
  | succ k ih =>
    rw [grid, tick_succ, NNReal.coe_add]
    refine (chance_union _ _).trans (le_trans ?_ (bound_step f a _ _ d.coe_nonneg hd))
    refine add_le_add ?_ (chance_choices _ _ ?_)
    · rw [chance_step h _ _ _ _ _ (idle_meas _ _), chance_idle h]
      exact mul_le_mul_of_nonneg_right (ih _ _ _) (Real.exp_pos _).le
    intro jc _
    refine (chance_union _ _).trans (add_le_add ?_ ?_)
    · rw [chance_step h _ _ _ _ _ (hit_meas _ _)]
      exact mul_le_mul (ih _ _ _) (chance_hit h _ _) (chance_nonneg _) (bound_nonneg _ _ _)
    · rw [chance_step h _ _ _ _ _ (rare_meas _ _ _)]
      exact mul_le_mul (ih _ _ _) (chance_rare h _ _) (chance_nonneg _) (bound_nonneg _ _ _)

end TetrominoDeposition.EveryJar.FrequentGrid
