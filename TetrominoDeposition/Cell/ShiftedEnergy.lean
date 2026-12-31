/-
Le Chen. Square bounds for the translated strip differences. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripInfinite

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {μ : Measure Catalogue} [IsProbabilityMeasure μ]
  {X Y K : Catalogue → ℝ} {B C : ℝ} {S T : Set ℤ} {i j : ℤ} {W L : ℕ}

lemma shifted_energy (hi : iIndepFun wholeRow μ) (hs : StripInvariant μ W)
    (hx : Measurable X) (hb : ∀ᵐ x ∂μ, |X x| ≤ 2*B) (L : ℕ) (i : ℤ) :
    (∫ x, stripDiff μ W (stripAverage W L X) i x ^ 2 ∂μ) ≤
      4*B^2 / (2*(L:ℝ)+1) := by
  let A := stripDiff μ W X
  let F := fun j x => A (i-j) (byStrips W j x) ^ 2
  have hm (k : ℤ) : MemLp (A k) 2 μ :=
    row_mem (stripDiff_meas μ W hx k) (stripDiff_bound hi W hb k)
  have hf (j : ℤ) : Integrable (F j) μ :=
    (hs j).integrable_comp_of_integrable (hm (i-j)).integrable_sq
  have he (j : ℤ) : (∫ x, F j x ∂μ) = ∫ x, A (i-j) x ^ 2 ∂μ :=
    (ramp_pull (hs j) (hm (i-j)).integrable_sq.aestronglyMeasurable.aemeasurable).integral_eq
  have hv := row_mem (stripDiff_meas μ W (stripAverage_meas W L hx) i)
    (stripDiff_bound hi W (stripAverage_bound hs L hb) i)
  have hu := (row_mem hx hb).integrable one_le_two
  have hn := integrable_finsetSum (shifts L) (f:=F) (fun j _ => hf j)
  refine le_trans (integral_mono_ae hv.integrable_sq
    (hn.div_const ((shifts L).card:ℝ)) ?_) ?_
  · filter_upwards [diff_stripAverage hi hs hx hu L i] with x h
    rw [h]
    exact shift_jensen L fun j => A (i-j) (byStrips W j x)
  rw [integral_div,integral_finsetSum _ (f:=F) (fun j _ => hf j),← strips_card]
  apply div_le_div_of_nonneg_right _ (shifts_pos L).le
  simp only [he]
  have hj := strip_bessel hi hx hb W ((shifts L).image fun j => i-j)
  rw [Finset.sum_image (fun _ _ _ _ h => sub_right_injective h)] at hj
  have h₁ : (∫ x, X x ^ 2 ∂μ) ≤ (2*B)^2 := by
    simpa [weightedSquare] using weighted_le (integrable_const (1:ℝ))
      (Eventually.of_forall fun _ => zero_le_one) hx hb
  exact (hj.trans h₁).trans_eq (by ring)

end Chord

end TetrominoDeposition.Cell
