/-
Le Chen. The two families of disjoint bins and their measurable readout. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.GridCover
public import TetrominoDeposition.Cell.AtomProduct

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Cell (RecordZ stored)
open Graphical (Counts Time)

variable {a b : ℝ} {n : ℕ} {J : Finset ℤ}

/-- Disjointness persists after truncation at zero and time reflection. -/
private lemma grid_apart (hab : a < b) {i j : Fin n} (hij : i < j) (f : Bool) :
    Disjoint (Ioc (if f then gridEdge a b n i else -gridEdge a b n (i.val+1)).toNNReal
      (if f then gridEdge a b n (i.val+1) else -gridEdge a b n i).toNNReal)
      (Ioc (if f then gridEdge a b n j else -gridEdge a b n (j.val+1)).toNNReal
      (if f then gridEdge a b n (j.val+1) else -gridEdge a b n j).toNNReal) := by
  have h := gridEdge_mono hab n (show i.val + 1 ≤ j.val from hij)
  apply Set.disjoint_left.mpr
  intro u hu hv
  cases f
  · exact hu.1.not_ge (hv.2.trans (Real.toNNReal_mono (neg_le_neg h)))
  · exact hv.1.not_ge (hu.2.trans (Real.toNNReal_mono h))

def gridBins (hab : a < b) (n : ℕ) (J : Finset ℤ) (f : Bool) :
    Cell.Bins (GridCoord n J) where
  tag := gridTag
  lo c := (if f then gridEdge a b n c.1 else -gridEdge a b n (c.1.val+1)).toNNReal
  hi c := (if f then gridEdge a b n (c.1.val+1) else -gridEdge a b n c.1).toNNReal
  le c := by
    have h := gridEdge_mono hab n (Nat.le_succ c.1.val)
    cases f
    · exact Real.toNNReal_mono (neg_le_neg h)
    · exact Real.toNNReal_mono h
  apart c d hcd he := by
    have h : c.1 ≠ d.1 := fun hh =>
      hcd (Prod.ext hh (Prod.ext (Subtype.ext (congrArg Prod.fst he)) (congrArg (fun z : Tag => z.2) he)))
    rcases lt_or_gt_of_ne h with hl|hl
    · exact grid_apart hab hl f
    · exact (grid_apart hab hl f).symm

lemma gridCount_meas (z : Tag) (l r : ℝ) : Measurable (fun x : RecordZ => gridCount x z l r) := by
  have m (u : Time) : Measurable (fun x : RecordZ => x z u) := measurable_id.eval.eval
  exact (measurable_of_countable (fun p : ℤ × ℤ => p.1.toNat - p.2.toNat)).comp
    ((m r.toNNReal).prodMk (m l.toNNReal))

lemma grid_meas (a b : ℝ) (n : ℕ) (J : Finset ℤ) : Measurable (grid a b n J) := by
  refine Measurable.of_eval fun c => ?_
  let l := gridEdge a b n c.1
  let r := gridEdge a b n (c.1.val+1)
  exact (measurable_of_countable (fun p : ℕ × ℕ => decide (0 < p.1 + p.2))).comp
    (((gridCount_meas (gridTag c) l r).comp measurable_fst).prodMk
      ((gridCount_meas (gridTag c) (-r) (-l)).comp measurable_snd))

end TetrominoDeposition.Shells.Interior
