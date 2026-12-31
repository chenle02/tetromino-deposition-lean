/-
Le Chen. Finite sequences of marked prefix exchanges. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.PatchSwap

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Shells.Selected

open Cell (RecordZ halfSwap)
open Graphical (Time Counts)

abbrev PatchCut := ℤ → Time

def patchChain : List PatchCut → RecordZ × RecordZ → RecordZ × RecordZ
  | [] => id
  | b :: bs => halfSwap (patchHorizon b) ∘ patchChain bs

def patchFlip (t : Time) (i : ℤ) : List PatchCut → Prop
  | [] => False
  | b :: bs => if t ≤ b i then ¬ patchFlip t i bs else patchFlip t i bs

lemma patchChain_meas (bs : List PatchCut) : Measurable (patchChain bs) := by
  induction bs with
  | nil => exact measurable_id
  | cons b bs ih => exact (Cell.halfSwap_meas (patchHorizon b)).comp ih

lemma patchChain_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {B : Ω → Cell.Bits} {α : unitInterval}
    (h : MarkedClocks α P N B) (bs : List PatchCut) :
    let Q := P.map (Cell.stored N B)
    MeasurePreserving (patchChain bs) (Q.prod Q) (Q.prod Q) := by
  induction bs with
  | nil => exact MeasurePreserving.id _
  | cons b bs ih => exact (Cell.halfSwap_law h (patchHorizon b)).comp ih

lemma patchChain_commute (b : PatchCut) (bs : List PatchCut) :
    Function.Commute (patchChain bs) (halfSwap (patchHorizon b)) := by
  induction bs with
  | nil => exact fun _ => rfl
  | cons c bs ih =>
    intro p
    rw [patchChain,comp_apply,comp_apply,ih p]
    simp only [halfSwap,Cell.splice_commute (patchHorizon c) (patchHorizon b)]

lemma patchChain_twice (bs : List PatchCut) : Involutive (patchChain bs) := by
  induction bs with
  | nil => exact fun _ => rfl
  | cons b bs ih =>
    intro p
    rw [patchChain,comp_apply,comp_apply,patchChain_commute b bs (patchChain bs p),ih p]
    simp only [halfSwap,Cell.splice_twice]

end TetrominoDeposition.Shells.Selected
