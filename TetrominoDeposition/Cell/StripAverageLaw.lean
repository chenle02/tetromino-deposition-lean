/-
Le Chen. Square bounds for the translated strip differences. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripShift

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {μ : Measure Catalogue} [IsProbabilityMeasure μ]
  {X Y K : Catalogue → ℝ} {B C : ℝ} {S T : Set ℤ} {i j : ℤ} {W L : ℕ}

lemma strips_card (L : ℕ) : ((shifts L).card:ℝ) = 2*(L:ℝ)+1 := by
  have h : (shifts L).card = 2*L+1 := by rw [shifts,Int.card_Icc]; omega
  exact_mod_cast h

lemma stripAverage_meas (W L : ℕ) (hx : Measurable X) :
    Measurable (stripAverage W L X) :=
  (Finset.measurable_fun_sum _ fun _ _ => hx.comp (move_rows_meas _)).div_const _

omit [IsProbabilityMeasure μ] in
lemma stripAverage_bound (hs : StripInvariant μ W) (L : ℕ)
    (hb : ∀ᵐ x ∂μ, |X x| ≤ B) : ∀ᵐ x ∂μ, |stripAverage W L X x| ≤ B := by
  have h : ∀ᵐ x ∂μ, ∀ j, |X (byStrips W j x)| ≤ B :=
    ae_all_iff.mpr fun j => (hs j).quasiMeasurePreserving.ae hb
  filter_upwards [h] with x hx
  rw [stripAverage,abs_div,abs_of_pos (shifts_pos L),div_le_iff₀ (shifts_pos L)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_comm B] using
    Finset.sum_le_sum (s:=shifts L) (fun j _ => hx j)

omit [IsProbabilityMeasure μ] in
lemma stripAverage_integral (hs : StripInvariant μ W) (L : ℕ) (hx : Integrable X μ) :
    (∫ x, stripAverage W L X x ∂μ) = ∫ x, X x ∂μ := by
  unfold stripAverage
  rw [integral_div,integral_finsetSum _ (f:=fun j x => X (moveRows (-(j*(W:ℤ))) x))
    (fun j _ => (hs j).integrable_comp_of_integrable hx)]
  have he (j : ℤ) : (∫ x, X (moveRows (-(j*(W:ℤ))) x) ∂μ) = ∫ x, X x ∂μ :=
    (ramp_pull (hs j) hx.aestronglyMeasurable.aemeasurable).integral_eq
  simp only [he,Finset.sum_const,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (shifts_pos L).ne'

end Chord

end TetrominoDeposition.Cell
