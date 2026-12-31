/-
Le Chen. The exterior moment with the same tests on every subfamily. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.Witness
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)

variable {Y : Type*} [MeasurableSpace Y] {I : Type} [Fintype I]

/-- This reader is independent of the chosen family and agrees at
every regular input, even when the centre is not used in a given sum. -/
def ReadsEvidence (v N r B W C : ℝ) (b : AxisZ × Y → Rewards)
    (E : Centre → Set (AxisZ × Y)) :=
  ∀ z, MeasurableSet (E z) ∧ ∀ w, RegularAxis w.1 →
    (w ∈ E z ↔ Evidence v N r B W C z w.1 (b w))

def tally (G : Centre → Set AxisZ) (E : Centre → Set (AxisZ × Y))
    (z : I → Centre) (w : AxisZ × Y) : ℝ≥0∞ :=
  ∑ i, ((E (z i)) ∩ Prod.fst ⁻¹' G (z i)).indicator (fun _ => (1:ℝ≥0∞)) w

/-- Every measurable exterior event is an allowed test. The conditional
expectation clause applies to every sub-sigma algebra of such events. -/
def Moment (ρ : Measure (AxisZ × Y)) (r W : ℝ) (p : ℕ) (K : ℝ≥0∞)
    (G : Centre → Set AxisZ) (E : Centre → Set (AxisZ × Y)) (z : I → Centre) : Prop :=
  let full : MeasurableSpace (AxisZ × Y) := inferInstance
  let Z := fun w => tally G E z w ^ p
  (∀ H : Set (AxisZ × Y), MeasurableSet H → Exterior r W z (fun w => w ∈ H) →
    (∫⁻ w in H, Z w ∂ρ) ≤ K * ρ H) ∧
  ∀ m : MeasurableSpace (AxisZ × Y), m ≤ full →
    (∀ H : Set (AxisZ × Y), MeasurableSet[m] H → Exterior r W z (fun w => w ∈ H)) →
    ∀ᵐ w ∂ρ, condLExp m ρ Z w ≤ K

end TetrominoDeposition.Shells.Count
