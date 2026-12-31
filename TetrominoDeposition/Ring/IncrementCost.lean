/-
Le Chen. Summing the one-step comparison over all younger ages. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.CostTarget
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

/-- Pair a young process with a process begun k launches earlier, and
sum the two older increments over a complete interval of ages. -/
lemma aging_bound {f d : ℕ → ℝ} {C : ℝ} (hC : 1 ≤ C) (h0 : f 0 = 0)
    (hf : ∀ j, f j ≤ C*j) (hd : ∀ j, d j = f (j+1) - f j)
    (hc : ∀ j k, d j ≤ 1 + 4 * d (k+j) + 4 * d k) (j : ℕ) :
    d j ≤ 1 + 8*C := by
  cases j with
  | zero =>
    rw [hd,h0]
    have h := hf 1
    rw [Nat.cast_one,mul_one] at h
    linarith
  | succ j =>
    let n := j+1
    have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.succ_pos _)
    have he : (n:ℝ)*d n ≤ (n:ℝ) + 4 * ∑ k ∈ Finset.range (n+n), d k := by
      have hh := Finset.sum_le_sum (s := Finset.range n) fun i _ => hc n i
      simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
        mul_one,← Finset.mul_sum,show ∀ i, i+n = n+i from fun i => Nat.add_comm i n] at hh
      rw [Finset.sum_range_add]
      linarith only [hh]
    simp_rw [hd] at he
    rw [Finset.sum_range_sub,h0,sub_zero,← hd] at he
    have ht := hf (n+n)
    rw [Nat.cast_add] at ht
    change d n ≤ _
    apply le_of_mul_le_mul_left _ hn
    linarith only [he,ht]

end TetrominoDeposition.Ring
