/-
Le Chen. Iterate the energy bound through the last partition. Book, Chapter 14 L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripIterationRecursion

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripIteration

theorem iterate (H : ℕ) (E : ℕ → ℝ) (D C Y : ℝ)
    (hc : 0 ≤ C) (hy : 0 ≤ Y) :
    let A := base H
    let N := 100*H
    E N ≤ 4*D*A^4*Y →
    (∀ d < N, 2*E d ≤ E (d+1)+C*A^(-(10:ℝ))*Y) →
    E 0 ≤ (C*A^(-(10:ℝ))+4*D*A^(-(96:ℝ)))*Y := by
  intro A N he hd
  let B := C*A^(-(10:ℝ))*Y
  have ha : 0 < A := Real.rpow_pos_of_pos (by norm_num) _
  have hb : 0 ≤ B := by unfold B; positivity
  have h (k : ℕ) (hk : k ≤ N) : (2:ℝ)^k*(E 0-B) ≤ E k-B := by
    induction k with
    | zero => simp
    | succ k ih =>
      have ht : 2*E k ≤ E (k+1)+B := hd k hk
      rw [pow_succ,mul_right_comm]
      linarith only [ht,ih (Nat.le_of_succ_le hk)]
  have hn : (2:ℝ)^N = A^100 := by
    unfold N A base
    rw [Real.rpow_natCast,mul_comm 100 H,pow_mul]
  have hp : (2:ℝ)^N * (E 0-B) ≤ 4*D*A^4*Y := by
    exact (h N le_rfl).trans ((sub_le_self _ hb).trans he)
  have hr : (2:ℝ)^N * A^(-(96:ℝ)) = A^4 := by
    rw [hn]
    have h₁ : A^100 = A^(100:ℝ) := by norm_cast
    rw [h₁,← Real.rpow_add ha]
    norm_num
  have cancel (a b c d : ℝ) (h : 0 < a) (hx : a*(b-c) ≤ a*d) :
      b ≤ c+d := by linarith only [(le_of_mul_le_mul_left hx h)]
  rw [add_mul]
  refine cancel ((2:ℝ)^N) _ _ _ (by positivity) ?_
  exact hp.trans_eq (by rw [← hr]; ring)

end StripIteration

end TetrominoDeposition.Cell
