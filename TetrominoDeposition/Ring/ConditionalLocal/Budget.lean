/-
Le Chen. Cost of all the dyadic returns, including the two uncovered pieces. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalLocal.Tiling
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Returns

open Graphical Confined Box Lift

/-- At the earlier levels each cell uses all its level-m descendants.
At tested levels the exponent m-j in natural numbers is zero. -/
def budget (m : ℕ) (b ρ : ℝ) (j : ℕ) := 2^(m-j) * b * ρ^j

def totalCost (m : ℕ) (ρ M : ℝ) :=
  2 * (2^m * (1-ρ)⁻¹) + 2 * (96 * Real.exp 1) * M

variable {n : Counts} {r : Cell.Bits} {s t : Time} {x : ℤ} {J : Set ℤ}
  {v b ρ M : ℝ} {m k : ℕ}

lemma fill_levels (hb : 0 < b) (hr : 0 < ρ) (hr' : ρ < 1) (hm : m ≤ k)
    (hc : ∀ j : ℕ, m ≤ j → j ≤ k → cells n r s t x J v j (b * ρ^j)) :
    ∀ j ≤ k, cells n r s t x J v j (budget m b ρ j) := by
  intro j hj
  rcases le_total m j with h|h
  · simpa only [budget,Nat.sub_eq_zero_of_le h,pow_zero,one_mul] using hc j h hj
  clear hj
  induction h using Nat.decreasingInduction with
  | self => simpa only [budget,Nat.sub_self,pow_zero,one_mul] using hc m le_rfl hm
  | of_succ i hi ih =>
    apply ih.up
    unfold budget
    rw [show m-i = m-(i+1)+1 by omega,pow_succ,pow_succ]
    have h : 2^(m-(i+1)) * b * ρ^i * ρ ≤ 2^(m-(i+1)) * b * ρ^i :=
      mul_le_of_le_one_right (by positivity) hr'.le
    linarith only [h]

lemma budget_sum (hb : 0 < b) (hr : 0 < ρ) (hr' : ρ < 1) (m k : ℕ) :
    (∑ j ∈ Finset.range (k+1), budget m b ρ j) ≤ 2^m * (1-ρ)⁻¹ * b := by
  calc
    _ ≤ ∑ j ∈ Finset.range (k+1), 2^m * b * ρ^j := by
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ?_ hb.le) (by positivity)
      exact pow_le_pow_right₀ one_le_two (Nat.sub_le _ _)
    _ ≤ 2^m * b * (1-ρ)⁻¹ := by
      rw [← Finset.mul_sum,← tsum_geometric_of_lt_one hr.le hr']
      exact mul_le_mul_of_nonneg_left
        ((summable_geometric_of_lt_one hr.le hr').sum_le_tsum _ (fun _ _ => by positivity))
        (by positivity)
    _ = _ := by ring

lemma line_from_cells (hn : regular n) (hst : s ≤ t) (hx : x ∈ J)
    (hv : 0 ≤ v) (hv' : v ≤ 96 * Real.exp 1)
    (hb : 0 < b) (hr : 0 < ρ) (hr' : ρ < 1) (hm : m ≤ k)
    (hl : ((t:ℝ)-s)/2^k ≤ M*b)
    (hc : ∀ j : ℕ, m ≤ j → j ≤ k → cells n r s t x J v j (b * ρ^j)) :
    line s t x J v (totalCost m ρ M * b) n r := by
  have hE (j : ℕ) (_ : j ≤ k) : 0 ≤ budget m b ρ j := by unfold budget; positivity
  apply line_raise (line_tile hn hst hx hv k _ hE (fill_levels hb hr hr' hm hc))
  have hlen := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
  have hmesh := mul_le_mul (mul_le_mul_of_nonneg_left hv' zero_le_two) hl
    (by positivity) (by positivity)
  unfold totalCost
  linarith only [budget_sum hb hr hr' m k,hmesh]

end TetrominoDeposition.Ring.Returns
