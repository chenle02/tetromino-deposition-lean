/-
Le Chen. Cumulative gap sums enumerate all successes. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.Failures

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {E : Type} {z : ℕ → E} {c : E}

lemma gap_sum (c : E) (z : ℕ → E) (m : ℕ) :
    (∑ i ∈ Finset.range (m+1), (gaps c z i + 1)) =
      failures c z + 1 + ∑ i ∈ Finset.range m, (gaps c (afterHit c z) i + 1) := by
  rw [Finset.sum_range_succ',add_comm]
  rfl

lemma sum_hit (h : Recurrent c z) (m k : ℕ)
    (he : k+1 = ∑ i ∈ Finset.range (m+1), (gaps c z i + 1)) : z k = c := by
  induction m generalizing z k with
  | zero =>
    rw [gap_sum, Finset.range_zero, Finset.sum_empty, add_zero] at he
    rw [Nat.add_right_cancel he]
    exact (first_spec h.exists).1
  | succ m ih =>
    rw [gap_sum] at he
    have hp : 0 < ∑ i ∈ Finset.range (m+1), (gaps c (afterHit c z) i + 1) := by
      rw [gap_sum]
      omega
    let j := k - (failures c z + 1)
    have hj : j+1 = ∑ i ∈ Finset.range (m+1), (gaps c (afterHit c z) i + 1) := by
      dsimp [j]
      omega
    have hit := ih h.after j hj
    change z (failures c z + 1 + j) = c at hit
    rwa [show failures c z + 1 + j = k by dsimp [j]; omega] at hit

lemma hit_sum (h : Recurrent c z) (k : ℕ) (hk : z k = c) :
    ∃ m : ℕ, k+1 = ∑ i ∈ Finset.range (m+1), (gaps c z i + 1) := by
  induction k using Nat.strong_induction_on generalizing z with
  | ind k ih =>
    have hb := not_lt.mp (fun ht => (first_spec h.exists).2 k ht hk)
    rcases hb.eq_or_lt with he | hl
    · refine ⟨0,?_⟩
      simp only [gap_sum, Finset.range_zero, Finset.sum_empty, add_zero, he]
    let j := k - (failures c z + 1)
    have hj : failures c z + 1 + j = k := by dsimp [j]; omega
    have hit : afterHit c z j = c := by
      change z (failures c z + 1 + j) = c
      rwa [hj]
    obtain ⟨m,hm⟩ := ih j (by omega) h.after hit
    refine ⟨m+1,?_⟩
    rw [gap_sum,← hm]
    omega

end TetrominoDeposition.Ring
