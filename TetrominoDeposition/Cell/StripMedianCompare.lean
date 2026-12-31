/-
Le Chen. The conditional lower median and independent strip replacement. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripMedianMoment
public import TetrominoDeposition.Cell.StripMedianExcess

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {μ : Measure Catalogue} [IsProbabilityMeasure μ]
  {G m : Catalogue → ℝ} {S : Set ℤ} {B : ℝ}

lemma rowLower_compare (hi : iIndepFun wholeRow μ) (S : Set ℤ)
    (hg : Measurable G) (hl : MemLp G 2 μ) (B : ℝ) :
    let L := fun x => max (|G x - rowLower μ S G x| - B) 0
    let H := fun p : Catalogue × Catalogue =>
      max (|G p.1 - G (takeRows S p.1 p.2)| - B) 0
    Integrable L μ ∧ Integrable H (μ.prod μ) ∧
    (∀ᵐ x ∂μ, L x ≤ 2 * ∫ y, H (x,y) ∂μ) ∧
    (∫ x, L x ∂μ) ≤ 2 * ∫ p, H p ∂μ.prod μ := by
  intro L H
  have h := hl.integrable one_le_two
  have hL : Integrable L μ :=
    median_excess_integrable h ((rowLower_mem hi S hg hl).integrable one_le_two) B
  have hH : Integrable H (μ.prod μ) := median_excess_integrable
    (measurePreserving_fst.integrable_comp_of_integrable h)
    ((select_mp hi S).integrable_comp_of_integrable h) B
  have hp : ∀ᵐ x ∂μ, L x ≤ 2 * ∫ y, H (x,y) ∂μ := by
    filter_upwards [hH.prod_right_ae] with x hx
    exact median_excess_point ((hg.comp (select_meas S)).comp measurable_prodMk_left)
      (rowLower_spec μ S hg x).1 (G x) B hx
  refine ⟨hL,hH,hp,?_⟩
  rw [integral_prod H hH,← integral_const_mul]
  exact integral_mono_ae hL (hH.integral_prod_left.const_mul 2) hp

end Chord

end TetrominoDeposition.Cell
