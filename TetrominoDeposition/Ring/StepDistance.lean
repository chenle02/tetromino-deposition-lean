/-
Le Chen. Two-sided distance bounds for a function of the launch count. Book, Chapter 17.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Nat.Init

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring

lemma step_dist {L : ℕ} [NeZero L] {C : ℝ} {f : ℕ → ℝ}
    (hf : ∀ j, 1 / (L : ℝ) ≤ f (j+1) - f j ∧ f (j+1) - f j ≤ C / (L : ℝ))
    (i j : ℕ) :
    |(i : ℝ) - j| / L ≤ |f i - f j| ∧ |f i - f j| ≤ C / (L : ℝ) * |(i : ℝ) - j| := by
  have bounds (a b : ℕ) (hab : b ≤ a) :
      ((a : ℝ) - b) / L ≤ f a - f b ∧ f a - f b ≤ C / (L : ℝ) * ((a : ℝ) - b) := by
    induction a, hab using Nat.le_induction with
    | base => simp
    | succ n _ ih =>
      rw [Nat.cast_succ, add_sub_right_comm, add_div, mul_add, mul_one,
        ← sub_add_sub_cancel (f (n+1)) (f n) (f b), add_comm (f (n+1) - f n)]
      exact ⟨add_le_add ih.1 (hf n).1, add_le_add ih.2 (hf n).2⟩
  have ordered (a b : ℕ) (hab : b ≤ a) :
      |(a : ℝ) - b| / L ≤ |f a - f b| ∧ |f a - f b| ≤ C / (L : ℝ) * |(a : ℝ) - b| := by
    have h := bounds a b hab
    have he : 0 ≤ (a : ℝ) - b := sub_nonneg.mpr (Nat.cast_le.mpr hab)
    rw [abs_of_nonneg he, abs_of_nonneg ((div_nonneg he (Nat.cast_nonneg L)).trans h.1)]
    exact h
  rcases le_total j i with h | h
  · exact ordered i j h
  · rw [abs_sub_comm (i : ℝ) (j : ℝ), abs_sub_comm (f i) (f j)]
    exact ordered j i h

end TetrominoDeposition.Ring
