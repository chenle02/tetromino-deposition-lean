/-
Le Chen. Signed storage agrees with the spliced count and mark sequence. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.PatchCounts
public import TetrominoDeposition.Shells.Selected.PatchWord

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Shells.Selected

open Graphical (Counts Time regular)
open Cell (Bits tally fieldOf storeField splice)

def patchBits (n m : Counts) (x y : Bits) (b : ℤ → Time) : Bits :=
  fun q => patchWord (fun k => x (q.1,k)) (fun k => y (q.1,k))
    (n q.1 (b q.1)) (m q.1 (b q.1)) q.2

lemma patchMarks_count (e : Bool) (x y : MarkWord) (i j n : ℕ) (h : i ≤ n) :
    (tally e (patchWord x y i j) (j+(n-i)) : ℤ) =
      (tally e y j : ℤ) + ((tally e x n : ℤ) - tally e x i) := by
  rw [← add_sub_assoc,eq_sub_iff_add_eq]
  exact_mod_cast patchWord_tail e x y i j n h

lemma patchMarks {n m : Counts} (hn : regular n) (hm : regular m) (x y : Bits) (b : ℤ → Time) :
    splice (patchHorizon b) (storeField (fieldOf n x)) (storeField (fieldOf m y)) =
      storeField (fieldOf (patchCounts n m b) (patchBits n m x y b)) := by
  funext z t
  obtain ⟨i,e⟩ := z
  let X k := x (i,k)
  let Y k := y (i,k)
  let Z := patchWord X Y (n i (b i)) (m i (b i))
  change (tally e Y (m i (min t (b i))) : ℤ) +
    ((tally e X (n i t) : ℤ) - tally e X (n i (min t (b i)))) =
    (tally e Z (patchCounts n m b i t) : ℤ)
  rcases le_or_gt t (b i) with h|h
  · rw [min_eq_left h,sub_self,add_zero,patchCounts,ite_eq_left h]
    exact congrArg Int.ofNat (patchWord_head e X Y _ _ _ ((hm i).2.1 h)).symm
  rw [min_eq_right h.le,patchCounts,ite_eq_right h.not_ge]
  exact (patchMarks_count e X Y _ _ _ ((hn i).2.1 h.le)).symm

end TetrominoDeposition.Shells.Selected
