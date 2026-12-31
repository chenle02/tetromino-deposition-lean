/-
Le Chen. Near equality of adjacent slopes controls a whole finite mesh. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapJensenDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages.Diagram

private lemma mesh_segment {g : ℤ → ℝ} {Q U : ℝ}
    (h : ∀ k : ℤ, |(k:ℝ)| ≤ Q → |g (k+1)-g k| ≤ U)
    (i : ℤ) (hi : |(i:ℝ)| ≤ Q) :
    |g i - g 0| ≤ |(i:ℝ)| * U := by
  induction i using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hn : |((n:ℤ):ℝ)| ≤ Q := by
      rw [Int.cast_add,Int.cast_one,Int.cast_natCast,abs_of_nonneg (by positivity)] at hi
      rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg n)]
      linarith
    refine (abs_sub_le _ (g n) _).trans ((add_le_add (h n hn) (ih hn)).trans_eq ?_)
    rw [Int.cast_add,Int.cast_one,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg n),
      abs_of_nonneg (by positivity)]
    ring
  | pred n ih =>
    have hn : |((-(n:ℤ) : ℤ):ℝ)| ≤ Q := by
      rw [Int.cast_sub,Int.cast_one,Int.cast_neg,Int.cast_natCast,← neg_add',abs_neg,
        abs_of_nonneg (by positivity)] at hi
      rw [Int.cast_neg,Int.cast_natCast,abs_neg,abs_of_nonneg (Nat.cast_nonneg n)]
      linarith
    have hh := h _ hi
    rw [sub_add_cancel,abs_sub_comm] at hh
    refine (abs_sub_le _ (g (-(n:ℤ))) _).trans ((add_le_add hh (ih hn)).trans_eq ?_)
    rw [Int.cast_sub,Int.cast_one,Int.cast_neg,Int.cast_natCast,abs_neg,
      abs_of_nonneg (Nat.cast_nonneg n),← neg_add',abs_neg,abs_of_nonneg (by positivity)]
    ring

private lemma mesh_linear {p g : ℤ → ℝ} {V S U Q : ℝ} (hV : 0 < V) (hp : p 0 = 0)
    (hd : ∀ k, p (k+1) - p k = V*g k) (hs : ∀ k : ℤ, |(k:ℝ)| ≤ Q → |g k-S| ≤ U)
    (q : ℤ) (hq : |(q:ℝ)| ≤ Q) :
    |p q - (q:ℝ)*V*S| ≤ |(q:ℝ)| * (V*U) := by
  let f := fun k : ℤ => p k - (k:ℝ)*V*S
  have hl (k : ℤ) (hk : |(k:ℝ)| ≤ Q) : |f (k+1)-f k| ≤ V*U := by
    have he : f (k+1) - f k = V*(g k-S) := by
      unfold f
      rw [Int.cast_add,Int.cast_one]
      linarith only [hd k]
    rw [he,abs_mul,abs_of_pos hV]
    exact mul_le_mul_of_nonneg_left (hs k hk) hV.le
  simpa only [f,hp,Int.cast_zero,zero_mul,sub_zero] using mesh_segment hl q hq

lemma mesh_affine {p g : ℤ → ℝ} {V S Q η : ℝ} (hV : 0 < V) (hQ : 0 < Q) (he : 0 < η)
    (hp : p 0 = 0) (hd : ∀ k, p (k+1) - p k = V*g k)
    (ha : ∀ k : ℤ, |(k:ℝ)| ≤ Q → |g (k+1) - g k| ≤ η)
    (m : ℤ) (hm : 0 < (m:ℝ)) (hM : |(m:ℝ)| ≤ Q) (hS : p m = (m:ℝ)*V*S)
    (q : ℤ) (hq : |(q:ℝ)| ≤ Q) :
    |p q - (q:ℝ)*V*S| ≤ 2*Q^2*η*V := by
  have hg (k : ℤ) (hk : |(k:ℝ)| ≤ Q) : |g k-g 0| ≤ Q*η :=
    (mesh_segment ha k hk).trans (mul_le_mul_of_nonneg_right hk he.le)
  have hs := mesh_linear hV hp hd hg m hM
  rw [hS,← mul_sub,abs_mul,abs_of_pos (mul_pos hm hV),abs_of_pos hm,← mul_assoc] at hs
  have ht := le_of_mul_le_mul_left hs (mul_pos hm hV)
  have hu (k : ℤ) (hk : |(k:ℝ)| ≤ Q) : |g k-S| ≤ 2*(Q*η) := by
    rw [two_mul]
    exact (abs_sub_le _ (g 0) _).trans (add_le_add (hg k hk) ((abs_sub_comm _ _).trans_le ht))
  refine (mesh_linear hV hp hd hu q hq).trans
    ((mul_le_mul_of_nonneg_right hq (by positivity)).trans_eq ?_)
  ring

end TetrominoDeposition.Ages.Diagram
