/-
Le Chen. One-cell specialization on the line. Book, Chapters 1, 2 and 16.
-/
module

public import TetrominoDeposition.Statement
public import TetrominoDeposition.Graphical.Target

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

abbrev Bits := ℤ × ℕ → Bool

def cell (e : Bool) : Mark := (19, e)
def marks (b : Bits) : Marks := fun i => cell (b i)

/-- Site-first coordinates, starting from the zero profile at time zero. -/
def flat (U : Flow ℕ) (n : Counts) (b : Bits) (i : ℤ) (t : Time) :=
  U n (marks b) 0 0 t i

/-- The supported rule has one reader. The sticky rule has three.
A stay earns one, a change of site earns zero. -/
def CellRule : Prop :=
  ∀ e : Bool, footprint (cell e) = {0} ∧
    readers (cell e) = (if e then {-1, 0, 1} else {0}) ∧
    (∀ c ∈ readers (cell e), weight (cell e) 0 c = if c = 0 then 1 else 0) ∧
    ∀ h : Profile ℕ, CellUpdate e (h (-1)) (h 0) (h 1) (raise (cell e) 0 h)

/-- A common reader, independent of α and the input space. On good clocks
the graphical solution and the elementary recursion have the same paths. -/
def Reader (U : Flow ℕ) : Prop :=
  Causal U ∧ ∀ n, good n → ∀ b : Bits,
    Evolves raise U n (marks b) ∧ PathFormula U n (marks b) ∧
    ∀ h, FlatPath n b h ↔ h = flat U n b

def Moments {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (H : Ω → ℤ → Time → ℕ) : Prop :=
  ∀ i t,
    (∀ k : ℕ, P.real {ω | 4*k ≤ H ω i t} ≤ (24 * (t : ℝ)) ^ k / k.factorial) ∧
    (∀ p : ℕ, Integrable (fun ω => (H ω i t : ℝ) ^ p) P) ∧
    MemLp (fun ω => (H ω i t : ℝ)) 2 P

/-- Existence of inputs and of a deterministic reader. Every such reader
gives the flat causal solution with pathwise uniqueness on a common event,
on every marked rate-one input space, including both endpoints of α. -/
def FlatConstruction.{u} : Prop :=
  CellRule ∧ (∃ U, Reader U) ∧
  ∀ α : unitInterval, InputsExist.{u} α ∧
    ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → Counts) (B : S → Bits), MarkedClocks α P N B →
      (α = 0 → ∀ᵐ ω ∂P, ∀ i, B ω i = false) ∧
      (α = 1 → ∀ᵐ ω ∂P, ∀ i, B ω i = true) ∧
      ∀ U, Reader U →
        let H := fun ω => flat U (N ω) (B ω)
        FlatSolution P N B H ∧ Moments P H

end TetrominoDeposition.Cell
