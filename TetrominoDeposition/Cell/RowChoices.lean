/-
Le Chen. Revealing independent strips from the left. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripRevelationTarget
public import TetrominoDeposition.Cell.MovingRowsClosure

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

def selectRows (S : Set ℤ) (p : Catalogue × Catalogue) := takeRows S p.1 p.2

lemma select_meas (S : Set ℤ) : Measurable (selectRows S) := by
  classical
  refine (Measurable.of_eval fun i => ?_).prodMk (Measurable.of_eval fun z => ?_)
  · by_cases hi : i ∈ S
    · simp only [ite_eq_left hi]
      exact measurable_fst.fst.eval
    simp only [ite_eq_right hi]
    exact measurable_snd.fst.eval
  by_cases hi : z.1 ∈ S
  · simp only [ite_eq_left hi]
    exact measurable_fst.snd.eval
  simp only [ite_eq_right hi]
  exact measurable_snd.snd.eval

lemma select_mp (hi : iIndepFun wholeRow μ) (S : Set ℤ) :
    MeasurePreserving (selectRows S) (μ.prod μ) μ :=
  measurePreserving_fst.comp (rows_preserving hi S)

lemma take_inter (S T : Set ℤ) (x y z : Catalogue) :
    takeRows T (takeRows S x y) z = takeRows (S ∩ T) x (takeRows T y z) := by
  apply Prod.ext
  · funext i
    by_cases hi : i ∈ T <;> by_cases hj : i ∈ S <;> simp [takeRows,hi,hj]
  funext p
  by_cases hi : p.1 ∈ T <;> by_cases hj : p.1 ∈ S <;> simp [takeRows,hi,hj]

lemma take_nested (h : S ⊆ T) (x y z : Catalogue) :
    takeRows S (takeRows T x y) z = takeRows S x z := by
  apply Prod.ext
  · funext i
    by_cases hi : i ∈ S
    · simp [takeRows,hi,h hi]
    simp [takeRows,hi]
  funext p
  by_cases hi : p.1 ∈ S
  · simp [takeRows,hi,h hi]
  simp [takeRows,hi]

end Chord

end TetrominoDeposition.Cell
