/-
Le Chen. Marked descendants on the line. Book, Chapters 13 and 14.
-/
module

public import TetrominoDeposition.Cell.ParentReadTarget
public import Mathlib.Data.Set.Card

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped ENNReal

abbrev ParentHistory := (Counts × Bits) × Bits

def moveHistory (d : ℤ) (p : ParentHistory) : ParentHistory :=
  (translate d p.1.1 p.1.2,p.2 ∘ bitShift d)

def turnHistory (p : ParentHistory) : ParentHistory :=
  ((reflectCounts p.1.1,reflectBits p.1.2),turnBits p.2)

/-- Priorities indexed at all launches. The supported sites ignore them.
Use β = 0 for left first and β = 1/2 for fair priorities. -/
def Priorities {Ω : Type*} [MeasurableSpace Ω] (β : unitInterval) (P : Measure Ω)
    (N : Ω → Counts) (B R : Ω → Bits) : Prop :=
  Measurable R ∧ IndepFun (fun ω => (N ω,B ω)) R P ∧
  iIndepFun (fun j ω => R ω j) P ∧
  ∀ j, HasLaw (fun ω => R ω j) (bernoulliMeasure true false β) P

def initialLine (u : ℝ) : Profile ℝ := fun x => u * (x:ℝ)

def ancestor (u : ℝ) (r t : Time) (p : ParentHistory) (y : ℤ) : ℤ :=
  let C := bestParents p.1.1 p.1.2 0 t (initialLine u) true p.2
  (selected p.1.1 C (Ioc r t) y).2.1

def descendants (u : ℝ) (r t : Time) (p : ParentHistory) := {y | ancestor u r t p y = 0}

/-- The choice law, its spatial symmetries and both marked-mass identities.
The times r,t are physical times, with site zero marked at r. -/
def DescendantMass.{u} : Prop :=
  ∀ (α β : unitInterval)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B →
    (∃ μ : Measure Bits, IsProbabilityMeasure μ ∧
      MarkedClocks α (P.prod μ) (N ∘ Prod.fst) (B ∘ Prod.fst) ∧
      Priorities β (P.prod μ) (N ∘ Prod.fst) (B ∘ Prod.fst) Prod.snd) ∧
    ∀ R : Ω → Bits, Priorities β P N B R →
    let H := fun ω => ((N ω,B ω),R ω)
    (β = 0 → ∀ᵐ ω ∂P, ∀ i, R ω i = false) ∧
    (∀ d, IdentDistrib (moveHistory d ∘ H) H P P) ∧
    ((β:ℝ) = 1/2 → IdentDistrib (turnHistory ∘ H) H P P) ∧
    ∀ (u : ℝ) (r t : Time), r ≤ t →
    let Z := ancestor u r t ∘ H
    let D := descendants u r t ∘ H
    AEMeasurable Z P ∧
    (∀ᵐ ω ∂P, (D ω).Finite ∧ OrdConnected (D ω)) ∧
    (∀ U : ParentHistory → ℝ≥0∞, Measurable U →
      (∫⁻ ω, ∑' y : ℤ, (D ω).indicator (fun i => U (moveHistory i (H ω))) y ∂P) =
        ∫⁻ ω, U (H ω) ∂P) ∧
    ∀ m : ℕ,
      Integrable (fun ω => ((min (D ω).ncard m : ℕ) : ℝ)) P ∧
      (∫ ω, ((min (D ω).ncard m : ℕ) : ℝ) ∂P) = P.real {ω | Z ω 0 ≠ Z ω m}

end TetrominoDeposition.Cell
