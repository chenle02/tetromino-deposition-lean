/-
Le Chen. Revealing independent strips from the left. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.DenseRows

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology symmDiff

variable {μ : Measure Catalogue} [IsProbabilityMeasure μ]
  {X Y Z : Catalogue → ℝ} {B C : ℝ} {S T : Set ℤ} {i j z : ℤ} {W : ℕ}

lemma take_other (S : Set ℤ) (x y : Catalogue) :
    takeRows S x y = takeRows Sᶜ y x := by
  apply Prod.ext
  · funext i
    by_cases hi : i ∈ S <;> simp [takeRows,hi]
  funext p
  by_cases hi : p.1 ∈ S <;> simp [takeRows,hi]

lemma right_segments (h : 0 < W) (J : Finset ℤ) :
    ∀ᶠ n : ℕ in atTop, (J : Set ℤ) ⊆ throughStrip W n := by
  apply J.finite_toSet.eventually_all.mpr
  intro z _
  filter_upwards [eventually_ge_atTop z.natAbs] with n hn
  have he := mul_le_mul_of_nonneg_left (by omega : (1:ℤ) ≤ W)
    (by omega : (0:ℤ) ≤ (n:ℤ)+1)
  rw [throughStrip,mem_Iio]
  omega

lemma left_segments (h : 0 < W) (J : Finset ℤ) :
    ∀ᶠ n : ℕ in atTop, (J : Set ℤ) ⊆ (throughStrip W (-(n:ℤ)-1))ᶜ := by
  apply J.finite_toSet.eventually_all.mpr
  intro z _
  filter_upwards [eventually_ge_atTop z.natAbs] with n hn
  have he := mul_le_mul_of_nonneg_left (by omega : (1:ℤ) ≤ W)
    (by omega : (0:ℤ) ≤ n)
  rw [mem_compl_iff,through_left,mem_Iio,neg_mul]
  omega

end Chord

end TetrominoDeposition.Cell
