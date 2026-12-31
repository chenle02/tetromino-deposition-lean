/-
Le Chen. T:line-variance. Average each centered variance over the suffix and sum the
reverse ranks. Book, Chapter 12.
-/
module

public import TetrominoDeposition.LineVariance.CountLowerSuffix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.LineVariance.CountLower

open Graphical TetrominoDeposition.Ring

/-- Tangent to the reciprocal at A. This form of Jensen uses only an
upper bound on the average number of candidate anchors. -/
private lemma reciprocal {l A m : ℝ} (hl : 0 < l) (ha : 0 < A) (hm : 0 < m) :
    2 / (l * A) - 1 / (l * A ^ 2) * m ≤ 1 / (l * m) := by
  field_simp
  linarith only [sq_nonneg (A - m)]

lemma rank : RankVarianceLower := by
  intro L _ hL μ _ j k
  let A := 4 + 32 * (k : ℝ) / L
  let M := fun u : Fin k → Letter L => ((suffixAnchors (List.ofFn u)).card : ℝ)
  have hl : 0 < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have ha : 0 < A := by unfold A; positivity
  have hm : (∫ u, M u ∂wordLaw L μ k) ≤ A := ((suffixLocalization L hL).2 μ k).2
  let c := 1 / ((L : ℝ) * A ^ 2)
  have hc : 0 ≤ c := by unfold c; positivity
  calc
    _ = 2 / ((L : ℝ) * A) - c * A - 1 / (L : ℝ) ^ 2 := by
      change 1 / ((L : ℝ) * A) - _ = _
      unfold c
      field_simp
      ring
    _ ≤ 2 / ((L : ℝ) * A) - c * (∫ u, M u ∂wordLaw L μ k) - 1 / (L : ℝ) ^ 2 :=
      sub_le_sub (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hm hc)) le_rfl
    _ = ∫ u, 2 / ((L : ℝ) * A) - c * M u - 1 / (L : ℝ) ^ 2 ∂wordLaw L μ k := by
      rw [integral_sub Integrable.of_finite Integrable.of_finite,
        integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul,
        integral_const, integral_const, probReal_univ, one_smul, one_smul]
    _ ≤ _ := by
      unfold avg
      refine integral_mono Integrable.of_finite Integrable.of_finite fun u => ?_
      have hM : 0 < M u := Nat.cast_pos.mpr (((suffixLocalization L hL).1
        (List.ofFn u)).2.2.1)
      exact (sub_le_sub (reciprocal hl ha hM) le_rfl).trans
        (suffix L hL μ j (List.ofFn u)).2.2.2

private def lower (L k : ℕ) : ℝ :=
  Real.log (1 + 8 * (k : ℝ) / L) / 32 - (k : ℝ) / (L : ℝ) ^ 2

/-- Compare the increment of the logarithm with the left endpoint
term at k. Each difference also subtracts exactly 1/L². -/
private lemma lower_step (L : ℕ) [NeZero L] (k : ℕ) :
    lower L (k + 1) - lower L k ≤
      1 / ((L : ℝ) * (4 + 32 * (k : ℝ) / L)) - 1 / (L : ℝ) ^ 2 := by
  have hl : 0 < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have h := log_gap (x := ((k : ℝ) + 1) / L) (y := (k : ℝ) / L)
    (by positivity) (by positivity)
  simp only [← mul_div_assoc] at h
  have he : (((k : ℝ) + 1) / L - (k : ℝ) / L) / (4 + 32 * (k : ℝ) / L) =
      1 / ((L : ℝ) * (4 + 32 * (k : ℝ) / L)) := by
    rw [← sub_div, add_sub_cancel_left, div_div]
  rw [he] at h
  unfold lower
  rw [Nat.cast_succ, add_div]
  linarith only [h]

/-- G1 counts from the last letter backwards. With k letters known,
there are n−1−k still unknown before the inserted letter. -/
lemma count : CountVarianceLower := by
  intro L _ hL μ _ n
  have hz : lower L 0 = 0 := by simp [lower]
  rw [(reverseInsertion L hL μ).2 n]
  calc
    _ = ∑ k ∈ Finset.range n, (lower L (k + 1) - lower L k) := by
      rw [Finset.sum_range_sub, hz, sub_zero]
      rfl
    _ ≤ _ := Finset.sum_le_sum fun k _ =>
      (lower_step L k).trans (rank L hL μ (n - 1 - k) k)

end TetrominoDeposition.LineVariance.CountLower
