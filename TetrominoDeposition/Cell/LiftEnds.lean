/-
Le Chen. Revealing independent strips from the left. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.RowLimits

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

abbrev endRows (W : ℕ) (n : ℕ) := selectRows (throughStrip W (n:ℤ))

abbrev startRows (W : ℕ) (n : ℕ) := selectRows (throughStrip W (-(n:ℤ)-1))

lemma limit_end (hi : iIndepFun wholeRow μ) (h : 0 < W) (hx : MemLp X 2 μ) :
    Tendsto (fun n : ℕ => rowLift (select_mp hi (throughStrip W n)) hx) atTop
      (𝓝 (rowLift measurePreserving_fst hx)) := by
  refine lift_tends (U := endRows W) (V := Prod.fst)
    (fun n => select_mp hi (throughStrip W n)) measurePreserving_fst ?_ hx
  intro J Y hJ
  filter_upwards [right_segments h J] with n hn
  exact funext fun p => sees_mono hJ hn p.1 p.2

lemma limit_start (hi : iIndepFun wholeRow μ) (h : 0 < W) (hx : MemLp X 2 μ) :
    Tendsto (fun n : ℕ => rowLift (select_mp hi (throughStrip W (-(n:ℤ)-1))) hx)
      atTop (𝓝 (rowLift measurePreserving_snd hx)) := by
  refine lift_tends (U := startRows W) (V := Prod.snd)
    (fun n => select_mp hi (throughStrip W (-(n:ℤ)-1))) measurePreserving_snd ?_ hx
  intro J Y hJ
  filter_upwards [left_segments h J] with n hn
  funext p
  change Y (takeRows _ p.1 p.2) = Y p.2
  rw [take_other,sees_mono hJ hn p.2 p.1]

end Chord

end TetrominoDeposition.Cell
