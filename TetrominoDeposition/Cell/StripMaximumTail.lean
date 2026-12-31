/-
Le Chen. Expected maximum length of a marked strip list. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripMaximumRetention
public import TetrominoDeposition.Cell.StripMaximumRatio

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Chord

namespace StripMaximum

variable {n K L j : ℕ} {H C : ℝ}

lemma tail (hH : 1 ≤ H) (ha : 3 ≤ base H) (hc : 1 ≤ C)
    (he : 4*Real.exp 2*(2*C+1) ≤ base H)
    (hr : 2067 + 20000*(divisions H + 2) ≤ base H)
    (hn : (n:ℝ) = (base H)^2000) (hk : (K:ℝ) ≤ periodRatio H ^ 10)
    (hl : (L:ℝ) ≤ C*n*(base H)^100) (hj : j < n)
    (ht : (n:ℝ)*(base H)^(-(65:ℝ)) ≤ (j:ℝ)+1) :
    let A := base H
    (2*(K:ℝ)+1) * (Real.exp 2 * n * (2*(L:ℝ)+(j+1:ℝ)) *
      (4*A^(-(256:ℝ))) / (j+1:ℝ)^2)^(j+1) ≤ A^(-(2065:ℝ)) := by
  intro A
  have h₁ : 1 ≤ base H := le_trans (by norm_num) ha
  have hp : 0 < A := zero_lt_one.trans_le h₁
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hm : (j:ℝ)+1 ≤ n := by exact_mod_cast hj
  have h := list_ratio h₁ hc he hn' hl ht hm
  have hd : 2067 + 20000*(divisions H + 2) ≤ ((j+1:ℕ):ℝ) := by
    rw [Nat.cast_add,Nat.cast_one]
    exact hr.trans (cutoff h₁ hn ht)
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by change 0 ≤ Real.exp 2 * n * (2*(L:ℝ)+(j+1:ℝ)) *
      (4*A^(-(256:ℝ))) / (j+1:ℝ)^2; positivity) h (j+1))
    (by positivity : 0 ≤ 2*(K:ℝ)+1)).trans (retention hH ha hk hd)

end StripMaximum

end TetrominoDeposition.Cell
