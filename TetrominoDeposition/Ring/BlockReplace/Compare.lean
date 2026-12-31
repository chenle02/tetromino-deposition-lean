/-
Le Chen. Propagating the block error and a simultaneous drop through the suffix. Book
L:rc-late, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.BlockReplace.Readout
public import TetrominoDeposition.Ring.ConditionalArray.Spread

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter

namespace TetrominoDeposition.Ring.BlockReplace

open Passages

variable {L : ℕ} [NeZero L] {w u : List (Letter L)}

/-- The suffix has the same flat reward in both comparisons. For its
lower bound take a maximizing predecessor for the flat input. -/
lemma suffix_bounds (hu : Fits u) (f : Surface L) (i : ZMod L) :
    low f + run u 0 i ≤ run u f i ∧ run u f i ≤ peak f + run u 0 i := by
  obtain ⟨x,hx⟩ := column_lower hu i
  refine ⟨(add_le_add_left (low_le f x) _).trans (hx f),?_⟩
  rw [add_comm]
  exact run_compare hu f 0 (peak f) (fun x => by simpa using le_peak f x) i

/-- Bound the error by the incoming range plus the block cost, with no
condition on the prefix. The diagonal passage supplies the lower side. -/
lemma gap_bound (z : Option (ZMod L)) (c : ℝ) (a : List (Letter L)) (hw : Fits w)
    (hu : Fits u) :
    |BlockReplace.height z a w u - proxy z c a u| ≤ flatRange a + cost w c := by
  apply readout_abs_sub
  intro i
  obtain ⟨hl,hp⟩ := suffix_bounds hu (run w (run a 0)) i
  rw [abs_sub_le_iff,cost]
  constructor
  · linarith only [hp,peak_step hw (run a 0) c,flatRange_nonneg a,deficit_nonneg w c]
  · rw [flatRange]
    linarith only [hl,low_step hw (run a 0) c,excess_nonneg w c]

/-- On a simultaneous shortfall the comparison improves by d at every
output, without an incoming range loss. -/
lemma drop_bound (z : Option (ZMod L)) (a : List (Letter L)) (hw : Fits w)
    (hu : Fits u) {c d : ℝ} (hd : ∀ i, run w 0 i ≤ c - d) :
    BlockReplace.height z a w u ≤ proxy z c a u - d := by
  obtain ⟨x,hx⟩ := peak_attained (run w 0)
  have hp : peak (run w 0) ≤ c - d := hx.trans_le (hd x)
  rw [sub_eq_add_neg]
  apply readout_le_add
  intro i
  linarith only [hp,peak_upper hw (run a 0),(suffix_bounds hu (run w (run a 0)) i).2]

end TetrominoDeposition.Ring.BlockReplace
