/-
Le Chen. A moment bound for a maximum error over finitely many sites. Book, Chapter 16. The
comparison follows sections 32 and 38 of the all-sticky draft directed by James Stephens.
-/
module

public import TetrominoDeposition.Gaussian.MeanBudget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

/-- The index that bounds the error may depend on the sample.
The threshold T is in the original height units. -/
lemma round_budget {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Finset ℤ} {p : ℕ} {T B C : ℝ} {f : Ω → ℝ} (u : ℤ → Ω → ℝ)
    (ht : 0 < T) (hp : p ≠ 0) (hn : ∀ i ∈ S, ∀ w, 0 ≤ u i w)
    (hm : ∀ i ∈ S, Integrable (fun w => u i w ^ p) μ ∧ (∫ w, u i w ^ p ∂μ) ≤ B)
    (hc : (S.card:ℝ) * B ≤ C * T^p) (he : ∀ w, ∃ i ∈ S, |f w| ≤ u i w) :
    MeanBudget μ f ((1+C)*T) := by
  let A (w : Ω) := ∑ i ∈ S, u i w ^ p
  have hi : Integrable A μ := integrable_finsetSum S fun i h => (hm i h).1
  have hj : Integrable (fun w => A w / T^p) μ := hi.div_const _
  have hs : (∫ w, A w ∂μ) ≤ C * T^p := by
    unfold A
    rw [integral_finsetSum S fun i h => (hm i h).1]
    refine le_trans (Finset.sum_le_sum fun i h => (hm i h).2) ?_
    rwa [Finset.sum_const,nsmul_eq_mul]
  refine MeanBudget.of_bound (g := fun w => (1 + A w / T^p)*T)
    (((integrable_const _).add hj).mul_const _) ?_ (Filter.Eventually.of_forall fun w => ?_)
  · rw [integral_mul_const, integral_add (integrable_const _) hj, integral_const,
      probReal_univ, one_smul, integral_div]
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
      ((div_le_iff₀ (pow_pos ht _)).mpr hs)) ht.le
  obtain ⟨i,hi',hb⟩ := he w
  have ha : u i w ^ p ≤ A w :=
    Finset.single_le_sum (f := fun j => u j w ^ p)
      (fun j hj' => pow_nonneg (hn j hj' w) p) hi'
  refine hb.trans ((div_le_iff₀ ht).mp ?_)
  have h0 := div_nonneg ((pow_nonneg (hn i hi' w) p).trans ha) (pow_nonneg ht.le p)
  rcases le_total (u i w/T) 1 with h|h
  · exact h.trans (le_add_of_nonneg_right h0)
  refine (le_self_pow₀ h hp).trans (le_trans ?_ (le_add_of_nonneg_left zero_le_one))
  rw [div_pow]
  exact div_le_div_of_nonneg_right ha (pow_nonneg ht.le _)

end TetrominoDeposition.Gaussian
