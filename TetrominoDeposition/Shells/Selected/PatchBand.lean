/-
Le Chen. Swap all unobserved marked clocks for a fixed trace pattern. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.PatchCuts
public import TetrominoDeposition.Shells.Selected.PatchParity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Shells.Selected

open Graphical (Counts)
open Cell (RecordZ)

variable {n : ℕ}

def swapBand (a L : ℝ) (D : Fin n → Finset ℤ) : RecordZ × RecordZ → RecordZ × RecordZ :=
  patchChain (bandCuts a L D)

lemma swapBand_meas (a L : ℝ) (D : Fin n → Finset ℤ) : Measurable (swapBand a L D) :=
  patchChain_meas _

lemma swapBand_twice (a L : ℝ) (D : Fin n → Finset ℤ) : Involutive (swapBand a L D) :=
  patchChain_twice _

lemma swapBand_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {B : Ω → Cell.Bits} {α : unitInterval}
    (h : MarkedClocks α P N B) (a L : ℝ) (D : Fin n → Finset ℤ) :
    let Q := P.map (Cell.stored N B)
    MeasurePreserving (swapBand a L D) (Q.prod Q) (Q.prod Q) :=
  patchChain_law h _

open scoped Classical in
lemma safe_swapBand {x y : RecordZ} {a L : ℝ} (h : SafePair x y) (ha : 0 ≤ a) (hL : 0 ≤ L)
    (D : Fin n → Finset ℤ) :
    let q := swapBand a L D (x,y)
    SafePair q.1 q.2 ∧
      (∀ t z, HalfJump q.1 t z ↔
        if OffTrace a L D (t:ℝ) z.1 then HalfJump y t z else HalfJump x t z) ∧
      (∀ t z, HalfJump q.2 t z ↔
        if OffTrace a L D (t:ℝ) z.1 then HalfJump x t z else HalfJump y t z) := by
  simpa only [swapBand,band_flip ha hL] using safe_chain h (bandCuts a L D)

end TetrominoDeposition.Shells.Selected
