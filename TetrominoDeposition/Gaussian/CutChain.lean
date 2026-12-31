/-
Le Chen. Telescope over full blocks between the extreme sites. Book, Chapter 16. The
comparison follows sections 32 and 38 of the all-sticky draft directed by James Stephens.
-/
module

public import TetrominoDeposition.Gaussian.CutGrid
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

variable {μ ν : Law} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {n d : ℕ} {K τ : ℝ} {D : ℝ≥0} {I : Finset ℤ} {a b : ℤ}

lemma cut_chain (hp : ProfileInput μ) (hw : Walk ν D)
    (hb : cutBound μ D n d τ K) (ht : 0 < τ) (hd : 1 ≤ d)
    (hs : I ⊆ Finset.Icc (-2*(n:ℤ)) n) (hv : ∀ i ∈ I, (d:ℤ) ∣ i)
    (ha : a ∈ I) (hb' : b ∈ I) (f : ℤ → ℝ) (k : ℕ) (hk : a + d*(k:ℤ) ≤ b) :
    |cutMean μ ν n τ I f (a+d*(k:ℤ)) - cutMean μ ν n τ I f a| ≤ (k:ℝ) * K := by
  induction k with
  | zero => simp
  | succ k ih =>
    let x := a + d*(k:ℤ)
    have he : a + d*((k+1:ℕ):ℤ) = x + d := by unfold x; push_cast; ring
    rw [he] at hk ⊢
    have hx : a ≤ x := le_add_of_nonneg_right (by positivity)
    have hvx : (d:ℤ) ∣ x := dvd_add (hv a ha) (dvd_mul_right _ _)
    have step := cut_grid hp hw hb ht hd hs hv ha hb' hvx hx hk f
    have prev := ih (show x ≤ b by omega)
    rw [Nat.cast_succ, add_mul, one_mul, add_comm ((k:ℝ)*K)]
    exact (abs_sub_le _ (cutMean μ ν n τ I f x) _).trans (add_le_add step prev)

/-- Compute the number of whole blocks even if only one site remains. -/
lemma block_count (hd : 1 ≤ d) (ha : (d:ℤ) ∣ a) (hb : (d:ℤ) ∣ b)
    (hlo : -2*(n:ℤ) ≤ a) (hhi : b ≤ (n:ℤ)) (hle : a ≤ b) :
    ∃ k : ℕ, a + d*(k:ℤ) = b ∧ (k:ℝ) * d ≤ 3*n := by
  obtain ⟨z,hz⟩ := dvd_sub hb ha
  have h0 : 0 ≤ z := by
    apply le_of_mul_le_mul_left _ (show (0:ℤ) < d by omega)
    rw [mul_zero, ← hz]
    omega
  refine ⟨z.toNat,by rw [Int.toNat_of_nonneg h0,← hz]; omega,?_⟩
  have h : ((z.toNat:ℤ) * d) ≤ 3*(n:ℤ) := by
    rw [Int.toNat_of_nonneg h0,mul_comm,← hz]
    omega
  exact_mod_cast h

end TetrominoDeposition.Gaussian
