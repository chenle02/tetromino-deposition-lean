/-
Le Chen. Pairing the terms of a uniform average over anchors. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Prize
public import TetrominoDeposition.Ring.DiscreteMean
public import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Ring

variable {L : ℕ} [NeZero L]

private lemma twin_sum_le (f g : ZMod (2*L) → ℝ)
    (h : ∀ i, f i + f (twin i) ≤ g i + g (twin i)) :
    (∑ i, f i) ≤ ∑ i, g i := by
  let τ : ZMod (2*L) ≃ ZMod (2*L) := ⟨twin,twin,fun i => twin_twin i,fun i => twin_twin i⟩
  have he (r : ZMod (2*L) → ℝ) : (∑ i, r (twin i)) = ∑ i, r i :=
    Equiv.sum_comp τ r
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, he f, he g] at hs
  linarith only [hs]

/-- Pair the two anchors before comparing the Bernoulli averages. -/
lemma emit_average {θ η : unitInterval} (hθη : θ ≤ η)
    (H : Sources (2*L) → ℝ)
    (h : ∀ i, H (i,false) + H (twin i,false) ≤ H (i,true) + H (twin i,true)) :
    (∫ p, H p ∂(uniformOn Set.univ).prod (bernoulliMeasure true false θ)) ≤
      ∫ p, H p ∂(uniformOn Set.univ).prod (bernoulliMeasure true false η) := by
  have hi (q : unitInterval) :
      Integrable H ((uniformOn Set.univ).prod (bernoulliMeasure true false q)) :=
    Integrable.of_finite
  rw [integral_prod H (hi θ), integral_prod H (hi η), uniform_average, uniform_average]
  refine div_le_div_of_nonneg_right (twin_sum_le (L := L) _ _ ?_) (Nat.cast_nonneg _)
  intro i
  simp only [integral_bernoulliMeasure, smul_eq_mul]
  have hle : (θ : ℝ) ≤ (η : ℝ) := hθη
  linarith only [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (h i))]

end TetrominoDeposition.Ring
