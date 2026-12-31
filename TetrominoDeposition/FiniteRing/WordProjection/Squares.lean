/-
Le Chen. L:word-projection, the second moment of the sum over translates. Book, Chapter 7.
-/
module

public import TetrominoDeposition.FiniteRing.WordProjection.Commute
public import TetrominoDeposition.Ring.WordAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.FiniteRing.Test

open MeasureTheory Graphical TetrominoDeposition.Ring

private lemma avg_sites {L : ℕ} [NeZero L] (μ : Measure Mark) [IsProbabilityMeasure μ]
    (k : ℕ) (F : ZMod L → List (Letter L) → ℝ) :
    avg L μ k (fun w => ∑ z, F z w) = ∑ z, avg L μ k (F z) := by
  unfold avg
  exact integral_finsetSum Finset.univ (f := fun z (u : Fin k → Letter L) => F z (List.ofFn u))
    (fun _ _ => Integrable.of_finite)

lemma squares {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]
    {P S : Finset (ZMod L)} {fast slow : List (Letter L)} (W : WordPair fast slow S P)
    {k : ℕ} {q : ℝ} (hq : 0 ≤ q) (U : ZMod L → List (Letter L) → ℝ)
    (h₂ : ∀ z, avg L μ k (fun w => U z w ^ 2) ≤ 2*q)
    (hdis : ∀ z z' : ZMod L, (¬ ∃ x : ZMod L, x-z ∈ P ∧ x-z' ∈ P) →
      avg L μ k (fun w => U z w * U z' w) = 0) :
    avg L μ k (fun w => (∑ z, U z w)^2) ≤ 78*q*L := by
  have pair (z y : ZMod L) : avg L μ k (fun w => U z w * U y w) ≤ 2*q := by
    calc
      _ ≤ avg L μ k (fun w => (U z w ^ 2 + U y w ^ 2) / 2) := by
        unfold avg
        refine integral_mono Integrable.of_finite Integrable.of_finite ?_
        intro u
        change U z (List.ofFn u) * U y (List.ofFn u) ≤
          (U z (List.ofFn u) ^ 2 + U y (List.ofFn u) ^ 2) / 2
        linarith only [sq_nonneg (U z (List.ofFn u) - U y (List.ofFn u))]
      _ = (avg L μ k (fun w => U z w ^ 2) + avg L μ k (fun w => U y w ^ 2)) / 2 := by
        unfold avg
        rw [integral_div, integral_add Integrable.of_finite Integrable.of_finite]
      _ ≤ _ := by linarith only [h₂ z, h₂ y]
  have row (z : ZMod L) : avg L μ k (fun w => ∑ y, U z w * U y w) ≤ 78*q := by
    rw [avg_sites μ k (fun y w => U z w * U y w)]
    have entry : ∀ y ∈ (Finset.univ : Finset (ZMod L)),
        avg L μ k (fun w => U z w * U y w) ≤
          if ∃ x : ZMod L, x-z ∈ P ∧ x-y ∈ P then 2*q else 0 := by
      intro y _
      split_ifs with h
      · exact pair z y
      · exact (hdis z y h).le
    refine (Finset.sum_le_sum entry).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc : ((Finset.univ.filter (fun y : ZMod L =>
        ∃ x : ZMod L, x-z ∈ P ∧ x-y ∈ P)).card : ℝ) ≤ 39 := by
      exact_mod_cast overlap_card W z
    exact (mul_le_mul_of_nonneg_right hc (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hq)).trans_eq
      (by ring)
  simp_rw [sq, Finset.sum_mul_sum]
  rw [avg_sites μ k (fun z w => ∑ y, U z w * U y w)]
  refine (Finset.sum_le_sum (fun z _ => row z)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_comm]

end TetrominoDeposition.FiniteRing.Test
