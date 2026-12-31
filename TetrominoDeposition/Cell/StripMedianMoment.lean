/-
Le Chen. The conditional lower median and independent strip replacement. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripMedianReader
public import TetrominoDeposition.Cell.StripMedianBound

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

lemma rowLower_square (hi : iIndepFun wholeRow μ) (S : Set ℤ)
    (hg : Measurable G) (hl : MemLp G 2 μ) :
    ∀ᵐ x ∂μ, (rowLower μ S G x)^2 ≤ 2 * rowMean μ S (fun y => (G y)^2) x := by
  filter_upwards [read_section hi S hl.integrable_sq] with x hx
  exact lower_half_square ((hg.comp (select_meas S)).comp measurable_prodMk_left)
    (rowLower_spec μ S hg x).1 hx

lemma rowLower_mem (hi : iIndepFun wholeRow μ) (S : Set ℤ)
    (hg : Measurable G) (hl : MemLp G 2 μ) : MemLp (rowLower μ S G) 2 μ := by
  have hm := rowLower_meas μ S hg
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  exact ((rowMean_int hi S hl.integrable_sq).const_mul 2).mono_nonneg
    (hm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun _ => sq_nonneg _)
    (rowLower_square hi S hg hl)

end Chord

end TetrominoDeposition.Cell
