/-
Le Chen. The closure. `UniformWinnerCount` (L:mix-count) follows from the
range, the tests for the slab and the good changes.
-/
module

public import TetrominoDeposition.Mix.CountGood
public import TetrominoDeposition.Mix.CountAbsorb
public import TetrominoDeposition.Mix.LevelTestsProof

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Mix

open Ages (Diagram)

universe v

/-- The recursion for all cuts. -/
theorem count_recursion (hL : LevelTests.{v}) (ht : UniformSlabTests.{v})
    (hg : UniformGoodChange.{v}) : CountRecursion.{v} := by
  obtain ⟨η,hη,hη1,cut⟩ := count_cut hL ht hg
  refine ⟨η,η/4,1,hη,hη1,by linarith,le_rfl,fun P _ j => ?_⟩
  obtain ⟨A,B,D,c,H,hA,hB,hD,hc,hH,cut⟩ := cut (η/4) (by linarith) (by linarith) j
  refine ⟨A,B,D,c,H,hA,hB,hD,hc,hH,fun S _ X T r _ hr hrT y h hh _ => ?_⟩
  lift T to ℝ≥0 using hr.trans hrT
  lift r to ℝ≥0 using hr
  exact cut S X T r (NNReal.coe_le_coe.1 hrT) y h hh

/-- **`UniformWinnerCount`**, from the range, the tests for the slab and the good changes. -/
theorem winner_count_of (hr : UniformRange.{v}) (ht : UniformSlabTests.{v})
    (hg : UniformGoodChange.{v}) : UniformWinnerCount.{v} :=
  winner_of_recursion (count_recursion (levelTests_of_range hr) ht hg)

end TetrominoDeposition.Mix
