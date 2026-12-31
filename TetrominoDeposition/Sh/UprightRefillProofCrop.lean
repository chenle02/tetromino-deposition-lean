/-
Le Chen. T:sh-order, I13 R2. L:sh-i13. Restriction to a time band commutes with an
arbitrary finite chain of exchanges. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofRegion
public import TetrominoDeposition.Shells.Variables.Restrictions

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill.BandLaw

open Graphical Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v
open Shells.Variables Shells.Selected
open Cell (Copies RecordZ)

lemma crop_splice (I : Band) (b : Cell.Horizon) (x y : RecordZ) :
    crop I (Cell.splice b x y) =
      Cell.splice (fun p => b p - (inner I).toNNReal) (crop I x) (crop I y) := by
  funext p t
  let a := (inner I).toNNReal
  let c := (span I).toNNReal
  simp only [crop,Cell.splice]
  change y p (min (a+min t c) (b p)) + (x p (a+min t c) - x p (min (a+min t c) (b p))) -
    (y p (min a (b p)) + (x p a - x p (min a (b p)))) =
    y p (a+min (min t (b p-a)) c) - y p a +
    (x p (a+min t c) - x p a - (x p (a+min (min t (b p-a)) c) - x p a))
  rcases le_total a (b p) with h|h
  · have he : min (a+min t c) (b p) = a+min (min t (b p-a)) c := by
      rw [min_right_comm]
      conv_rhs => rw [← min_add_add_left]
      rw [add_tsub_cancel_of_le h]
    rw [he,min_eq_left h]
    ring
  · rw [min_eq_right (h.trans (le_add_of_nonneg_right (bot_le))),min_eq_right h,
      tsub_eq_zero_of_le h,min_eq_right (show 0 ≤ t from bot_le),
      min_eq_left (show 0 ≤ c from bot_le),add_zero]
    ring

def trim (I : Band) (b : PatchCut) : PatchCut := fun i => b i - (inner I).toNNReal

lemma crop_chain (I : Band) (bs : List PatchCut) (z : RecordZ × RecordZ) :
    Prod.map (crop I) (crop I) (patchChain bs z) =
      patchChain (bs.map (trim I)) (Prod.map (crop I) (crop I) z) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons,patchChain,patchChain,comp_apply,comp_apply,← ih]
    exact Prod.ext (crop_splice I _ _ _) (crop_splice I _ _ _)

def bandSwap (I : Band) (a b : ℝ) (F : Set ℤ) :=
  patchChain ((if I.1 then boxCuts a b F else boxCuts (-b) (-a) F).map (trim I))

lemma crop_swap (I : Band) (a b : ℝ) (F : Set ℤ) (z : Copies) :
    readBand I (swapBox a b F z) = bandSwap I a b F (readBand I z) := by
  rcases I with ⟨_|_,i⟩
  · exact crop_chain (false,i) (boxCuts (-b) (-a) F) (z.1.2,z.2.2)
  · exact crop_chain (true,i) (boxCuts a b F) (z.1.1,z.2.1)

end TetrominoDeposition.Sh.Upright.Refill.BandLaw
