/-
Le Chen. A common allowance for a deterministic piece over a wider interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.Spread
public import TetrominoDeposition.Ages.FullChainPiece
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {k K : ℝ}

/-- The quadratic term of the exponential at k*N/2 covers the cost of N boxes. -/
lemma spread_full_size (hk : 0 < k) (hK : 0 < K) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ z : ℝ, 1 ≤ z →
      N * (K * Real.exp (-k*(z*N))) ≤ Real.exp 6 * Real.exp (-z) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max (2/k) (8*K/k^2))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hN
  have hn : 0 < (N:ℝ) := (show 0 < 8*K/k^2 by positivity).trans h₂
  have hs := (div_le_iff₀' hk).mp h₁.le
  have hc := (div_le_iff₀' (pow_pos hk 2)).mp h₂.le
  have he : (k*N/2)^2 / 2 ≤ Real.exp (k*N/2) := by
    simpa only [show (2:ℕ).factorial = 2 from rfl,Nat.cast_ofNat] using
      Real.pow_div_factorial_le_exp (k*N/2) (by positivity) 2
  have hb : (N:ℝ)*K ≤ Real.exp (k*N/2) :=
    le_trans (by linarith only [mul_le_mul_of_nonneg_right hc hn.le]) he
  refine ⟨N,Nat.cast_pos.mp hn,?_⟩
  intro z hz
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [hs,hz,mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hz)]

lemma spread_full (hk : 0 < k) (hK : 0 < K) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
      {u r l D ξ p : ℝ}, X.KernelInput → X.Tails k K u r l D ξ →
      0 ≤ r → 0 < l → 0 < D → p ∈ Icc 0 r → X.FullTail u p l ξ (N*D) (X.speed u) := by
  obtain ⟨N,hN,hb⟩ := spread_full_size hk hK
  refine ⟨N,hN,?_⟩
  intro Ω _ X u r l D ξ p hker ht hr hl hD hp a ha z G hG
  rcases le_total z 1 with hz | hz
  · refine measureReal_le_one.trans ?_
    rw [← Real.exp_add,Real.one_le_exp_iff]
    linarith only [hz]
  have hz' : 1 ≤ z*(N:ℝ) := one_le_mul_of_one_le_of_one_le hz (by exact_mod_cast hN)
  let E (y : ℤ) := {ω | ∃ x q, X.HasScore a p u x y ω q ∧
    z*N*D < q - p*X.speed u + l/2 * |(x:ℝ)-y-ξ*p|}
  have hF (F : Finset ℤ) (hf : ∀ i ∈ F, ∀ j ∈ F, (i:ℝ)-j ≤ D/l) :
      X.law.real {ω | ∃ y ∈ F, ω ∈ E y} ≤ K*Real.exp (-k*(z*N)) :=
    tails_piece hker ht hr hl hD ha hp hz' F hf
  rw [mul_div_assoc] at hG
  rw [← mul_assoc z (N:ℝ) D]
  exact (spread (div_pos hD hl) hN E hF G hG).trans (hb z hz)

end TetrominoDeposition.Ages.Diagram
