/-
Le Chen. The conditional lower median and independent strip replacement. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripMedianLeast
public import TetrominoDeposition.Cell.VisibleDiff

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

def rowLower (μ : Measure Catalogue) (S : Set ℤ) (G : Catalogue → ℝ) (x : Catalogue) :=
  lowerHalf μ fun y => G (takeRows S x y)

lemma rowLower_sees (μ : Measure Catalogue) (S : Set ℤ) (G : Catalogue → ℝ) :
    seesRows S (rowLower μ S G) := by
  intro x y
  simp only [rowLower,take_nested (Subset.refl S)]

lemma rowLower_spec (μ : Measure Catalogue) [IsProbabilityMeasure μ]
    (S : Set ℤ) (hg : Measurable G) (x : Catalogue) :
    isMedian μ (fun y => G (takeRows S x y)) (rowLower μ S G x) ∧
    ∀ r : ℝ, rowLower μ S G x ≤ r ↔ 1/2 ≤ μ.real {y | G (takeRows S x y) ≤ r} :=
  lowerHalf_spec μ ((hg.comp (select_meas S)).comp measurable_prodMk_left)

lemma rowLower_meas (μ : Measure Catalogue) [IsProbabilityMeasure μ]
    (S : Set ℤ) (hg : Measurable G) : Measurable (rowLower μ S G) := by
  refine measurable_of_Iic fun r => ?_
  have h := measurableSet_le (hg.comp (select_meas S)) (measurable_const (a:=r))
  have e : rowLower μ S G ⁻¹' Iic r =
      {x | 1/2 ≤ μ.real {y | G (takeRows S x y) ≤ r}} := by
    ext x
    exact (rowLower_spec μ S hg x).2 r
  rw [e]
  exact measurableSet_le measurable_const
    (measurable_measure_prodMk_left (ν:=μ) h).ennreal_toReal

end Chord

end TetrominoDeposition.Cell
