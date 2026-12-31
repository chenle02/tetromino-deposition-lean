/-
Le Chen. Restricting the covariance to the retained strips. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.RetainedEnergy

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {μ : Measure Catalogue} [IsProbabilityMeasure μ]
  {V G Y : Catalogue → ℝ} {B : ℝ} {S A C : Set ℤ} {i : ℤ} {W K : ℕ}

lemma retained_empty (μ : Measure Catalogue) (V : Catalogue → ℝ) (x : Catalogue) :
    rowMean μ ∅ V x = ∫ y, V y ∂μ := by
  have ht (y : Catalogue) : takeRows ∅ x y = y := by
    apply Prod.ext
    · funext i
      simp [takeRows]
    funext p
    simp [takeRows]
  simp only [rowMean,ht]

lemma retained_center (hi : iIndepFun wholeRow μ)
    (hs : S ⊆ A) (hd : S ∩ C = ∅) (hu : Integrable V μ)
    (hz : (∫ x, V x ∂μ) = 0) :
    ∀ᵐ x ∂μ, rowMean μ S (V - rowBand μ A C V) x = 0 := by
  have ha := rowMean_int hi A hu
  have hc := rowMean_int hi C hu
  filter_upwards [rowMean_sub hi S hu (ha.sub hc),rowMean_sub hi S ha hc,
    rowMean_inter hi S A hu,rowMean_inter hi S C hu] with x h h' h₁ h₂
  unfold rowBand
  rw [h,Pi.sub_apply,h',Pi.sub_apply,h₁,h₂,inter_eq_self_of_subset_left hs,hd,
    retained_empty,hz,sub_zero,sub_self]

lemma residual_bound (hi : iIndepFun wholeRow μ) (A C : Set ℤ)
    (hb : ∀ᵐ x ∂μ, |V x| ≤ B) :
    ∀ᵐ x ∂μ, |(V - rowBand μ A C V) x| ≤ B+(B+B) := by
  filter_upwards [hb,band_bound hi A C hb] with x hv h
  exact (abs_sub _ _).trans (add_le_add hv h)

end Chord

end TetrominoDeposition.Cell
