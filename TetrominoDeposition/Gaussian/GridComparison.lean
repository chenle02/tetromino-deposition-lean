/-
Le Chen. Return to the ordinary maximum at the rounded sites. Book, Chapter 16. The comparison
follows sections 32 and 38 of the all-sticky draft directed by James Stephens.
-/
module

public import TetrominoDeposition.Gaussian.SmoothGrid
public import TetrominoDeposition.Gaussian.RemoveSmooth
public import TetrominoDeposition.Gaussian.RoundScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

variable {μ ν : Law} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {n d : ℕ} {C τ : ℝ} {D : ℝ≥0} {I : Finset ℤ}

lemma compare_bridge {a b c d A B E : ℝ} (ha : |a-b| ≤ A) (hb : |b-c| ≤ B)
    (hc : |d-c| ≤ E) : |a-d| ≤ A+B+E := by
  rw [abs_sub_comm] at hc
  exact (abs_sub_le a c d).trans (add_le_add
    ((abs_sub_le a b c).trans (add_le_add ha hb)) hc)

lemma grid_comparison (hp : ProfileInput μ) (hw : Walk ν D)
    (hb : cutBound μ D n d τ (C * ((d:ℝ)/n) * τ))
    (hc : 0 < C) (ht : 0 < τ) (hd : 1 ≤ d) (hdn : d ≤ n)
    (hI : I.Nonempty) (hi : I ⊆ radius n) (f : ℤ → ℝ) :
    let J := I.image (gridRound d)
    |(∫ X, offered J (hI.image _) f X ∂μ) - (∫ Y, offered J (hI.image _) f Y ∂ν)| ≤
      (3*C + 2 * Real.log (3*(n:ℝ))) * (Real.sqrt n * τ) := by
  intro J
  have hj : J.Nonempty := hI.image _
  let s := Real.sqrt n
  let g := fun i => f i / s
  have hn := hd.trans hdn
  have h₁ := remove_smooth (fun i => (hp.2.1 i).1) hn ht hj f
  have h₂ := remove_smooth (fun i => (walk_mean hw i).1) hn ht hj f
  have h₃ := smooth_grid hp hw hb hc ht hd hdn hI hi g
  have hm := mul_le_mul_of_nonneg_right h₃ (Real.sqrt_nonneg n)
  rw [← abs_of_nonneg (Real.sqrt_nonneg n),← abs_mul,sub_mul,abs_of_nonneg (Real.sqrt_nonneg n)]
    at hm
  have hl : Real.log J.card ≤ Real.log (3*(n:ℝ)) :=
    Real.log_le_log (Nat.cast_pos.mpr (Finset.card_pos.mpr hj))
      ((Nat.cast_le.mpr Finset.card_image_le).trans (radius_card hn hi))
  refine (compare_bridge h₁ hm h₂).trans ?_
  calc
    _ = (3*C + 2 * Real.log J.card) * (Real.sqrt n * τ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hl (by norm_num))) (by positivity)

end TetrominoDeposition.Gaussian
