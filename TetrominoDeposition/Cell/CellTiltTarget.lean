/-
Le Chen. The single cell on the line, score and height, reflection, and tilt. Book, Chapters 1
and 4.
-/
module

public import TetrominoDeposition.Cell.VelocityTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- A one-cell jar with sticky probability α. -/
def cellLaw (α : unitInterval) := bernoulliMeasure (cell true) (cell false) α

def reflectCounts (n : Counts) : Counts := fun i => n (-i)
def reflectBits (b : Bits) : Bits := fun p => b (-p.1,p.2)

/-- Spatial reflection only. Arrival numbers and physical times are unchanged. -/
def CellReflection : Prop :=
  ∀ (n : Counts) (b : Bits) (w : Window),
    (∀ x y, passage (reflectCounts n) (marks (reflectBits b)) w.val.1 w.val.2 x y =
      passage n (marks b) w.val.1 w.val.2 (-x) (-y)) ∧
    ∀ z side u, lineScore (reflectCounts n) (marks (reflectBits b)) z w side u =
      lineScore n (marks b) (-z) w side (-u)

/-- The real flow starts at time zero from the unrestricted affine profile. -/
def TiltIdentity : Prop :=
  ∃ U : Flow ℝ, Causal U ∧ ∀ n, good n → ∀ b : Marks,
    Evolves realStep U n b ∧ ∀ (t : Time) (z : ℤ) (u : ℝ),
      U n b 0 (fun x => u * (x : ℝ)) t z - u * (z : ℝ) =
        lineScore n b z (initialWindow t) .output u

/-- One-cell specialization of the tilt bounds, for each fixed positive
sticky probability. Link the integer flat solution with the zero-tilt score
simultaneously at every site and time. -/
def CellTilt.{u} : Prop :=
  TiltIdentity ∧ CellReflection ∧
  ∀ α : unitInterval, 0 < (α : ℝ) →
    (cellLaw α).real {g | interacting g} = (α : ℝ) ∧
    ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → Counts) (B : S → Bits), MarkedClocks α P N B →
      let M := marks ∘ B
      let v := velocity P N M
      Inputs (cellLaw α) P N M ∧
      IdentDistrib (fun ω => (reflectCounts (N ω),reflectBits (B ω)))
        (fun ω => (N ω,B ω)) P P ∧
      (∀ H, FlatSolution P N B H → ∀ᵐ ω ∂P, ∀ (z : ℤ) (t : Time),
        (H ω z t : ℝ) = scoreFromZero N M .output 0 z t ω) ∧
      ConvexOn ℝ Set.univ v ∧ (∀ u w, |v u - v w| ≤ 96 * Real.exp 1 * |u-w|) ∧
      ∀ u, v (-u) = v u ∧ v 0 ≤ v u ∧ max 1 ((α : ℝ)*|u|) ≤ v u ∧
        v u ≤ 96 * Real.exp 1 * (1+|u|)

end TetrominoDeposition.Cell
