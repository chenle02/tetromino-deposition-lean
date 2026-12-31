/-
Le Chen. One block of launches in the recursion for the range. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.CountRange.Pairs
public import TetrominoDeposition.Ring.ConditionalArray.Contract
public import TetrominoDeposition.Ring.ConditionalArray.Spread
public import TetrominoDeposition.Ring.Strip
public import TetrominoDeposition.Ring.Miss
public import TetrominoDeposition.Ring.Observe
public import TetrominoDeposition.Ring.Launch
public import TetrominoDeposition.Ring.Blocks

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Ring.CountRange

open Graphical Passages

attribute [local instance] Lift.wordSpace Lift.wordSingleton

universe u

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
/-- The first j+m letters are the first j and then the block of m. -/
lemma pre_later (z : ℕ → Letter L) (j m : ℕ) : pre z (j + m) = pre z j ++ pre (later j z) m :=
  pre_add z j m

/-- One block of m launches after the first j: the range after the block
is controlled by 4^(-1/q) times the range before it, plus 2E and the cost
of the block, when the block fails all pairs with probability ≤ 1/4. -/
lemma block_step (hL : 3 ≤ L) {α : unitInterval} {S : Type u} [MeasurableSpace S]
    {Q : Measure S} [IsProbabilityMeasure Q] {Z : S → ℕ → Letter L}
    (hZ : IID Q (letterLaw L (Cell.cellLaw α)) Z) {q : ℝ} (hq : 1 ≤ q)
    (j m : ℕ) (h E : ℝ) (hE : 0 ≤ E)
    (hp : Q.real {ξ | ¬ allPairs (pre (later j (Z ξ)) m) h E} ≤ 1/4)
    (hz : MemLp (fun ξ => cost (pre (later j (Z ξ)) m) h) (ENNReal.ofReal q) Q)
    (hx : MemLp (fun ξ => flatRange (pre (Z ξ) j)) (ENNReal.ofReal q) Q) :
    MemLp (fun ξ => flatRange (pre (Z ξ) (j+m))) (ENNReal.ofReal q) Q ∧
      lpNorm (fun ξ => flatRange (pre (Z ξ) (j+m))) (ENNReal.ofReal q) Q ≤
        (1/4 : ℝ) ^ (1/q) * lpNorm (fun ξ => flatRange (pre (Z ξ) j)) (ENNReal.ofReal q) Q +
          2*E + lpNorm (fun ξ => cost (pre (later j (Z ξ)) m) h) (ENNReal.ofReal q) Q := by
  set F : Set S := {ξ | ¬ allPairs (pre (later j (Z ξ)) m) h E}
  have mW : MeasurableSet {z : ℕ → Letter L | ¬ allPairs (pre z m) h E} :=
    (pre_meas (L := L) m) (show MeasurableSet {l : List (Letter L) | ¬ allPairs l h E} from trivial)
  have mF : MeasurableSet F := (hZ.later j).1 mW
  have my : Measurable fun ξ => flatRange (pre (Z ξ) (j+m)) :=
    ((list_meas flatRange).comp (pre_meas (j+m))).comp hZ.1
  -- the range before the block and the failure of the block are independent
  have hi : IndepFun (fun ξ => flatRange (pre (Z ξ) j)) (F.indicator (fun _ => (1:ℝ))) Q := by
    let f : (Fin j → Letter L) → ℝ := fun v => flatRange (List.ofFn v)
    let g : (ℕ → Letter L) → ℝ :=
      {z : ℕ → Letter L | ¬ allPairs (pre z m) h E}.indicator (fun _ => (1:ℝ))
    have mf : Measurable f := measurable_of_countable _
    have mg : Measurable g := measurable_const.indicator mW
    refine ((hZ.strip j).comp mf mg).congr (Eventually.of_forall fun ξ => ?_)
      (Eventually.of_forall fun ξ => rfl)
    show flatRange (List.ofFn fun i : Fin j => Z ξ i.val) = flatRange ((List.range j).map (Z ξ))
    rw [prefix_list]
  -- the recursion for one block
  have hd : ∀ᵐ ξ ∂Q, flatRange (pre (Z ξ) (j+m)) ≤
      (@ite ℝ (ξ ∈ F) (Classical.propDecidable _) (flatRange (pre (Z ξ) j)) (2*E)) +
        cost (pre (later j (Z ξ)) m) h := by
    filter_upwards [hZ.fits_ae (cell_admissible hL α)] with ξ hf
    have hfm : Fits (pre (later j (Z ξ)) m) := fun a ha => hf (j+m) a (by
      change a ∈ pre (Z ξ) (j+m)
      rw [pre_later]
      exact List.mem_append_right _ ha)
    rw [pre_later]
    exact flatRange_block hfm (pre (Z ξ) j) h E
  exact contract hq hx my (Eventually.of_forall fun _ => flatRange_nonneg _) hz mF hp hi
    (mul_nonneg two_pos.le hE) hd

end TetrominoDeposition.Ring.CountRange
