/-
Le Chen. The width lower bound from separation under either clock. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.PairWidth.Identity
public import TetrominoDeposition.Ring.PairWidth.Jensen
public import TetrominoDeposition.Ring.PairWidth.Averaging

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ring

/-- E:rc-pairs and the lower bound from the mean absolute difference
on pairs at cyclic distance at least L/3. -/
theorem pairWidth.{u} : PairWidth.{u} := by
  intro L _
  refine ⟨PairWidth.identity, PairWidth.count, ?_⟩
  intro Ω _ P _ H hH
  refine ⟨PairWidth.expected hH, ?_⟩
  intro hL c hc h
  rw [PairWidth.expected hH]
  apply PairWidth.average hL _ (fun x y => integral_nonneg fun _ => sq_nonneg _)
    (by positivity)
  intro x y hxy
  exact PairWidth.jensen ((hH x).sub (hH y)) hc (h x y hxy)

end TetrominoDeposition.Ring
