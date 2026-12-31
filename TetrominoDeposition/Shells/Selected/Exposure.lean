/-
Le Chen. Conditional domination given either extreme winner. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.Observation

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

variable {m : ℕ}

def Avoiding (v T a t : ℝ) (site : Fin m → ℤ) (r : Fin m → ℝ)
    (right : Bool) (L : Test) (X : AxisZ) : Prop :=
  ∃ q p : History, Chosen T site r right X q ∧ L.passes v a t X p ∧ p.Apart q none

/-- Conditional domination integrated over any disjoint observation
events. An observed label picks a test with fixed cuts. The labels
need not cover all records. Integer intervals and the integer reward
threshold at a fixed duration permit countably many choices. -/
def Exposure (μ : Measure AxisZ) (v : ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → ∀ m : ℕ, 0 < m → ∀ (site : Fin m → ℤ) (r : Fin m → ℝ)
    (right : Bool) (a t : ℝ), 0 ≤ a → 0 ≤ t → a+t ≤ T →
    ∀ (ι : Type) [Countable ι] (L : ι → Test), (∀ i, (L i).fits a t) →
      ∃ E F : ι → Set AxisZ,
        (∀ i, Reads (fun X => ∃ p, (L i).passes v a t X p) (E i) ∧
          Reads (Avoiding v T a t site r right (L i)) (F i)) ∧
        ∀ A : ι → Set AxisZ, (∀ i, Observed T a t site r right (A i)) →
          Pairwise (fun i j => Disjoint (A i) (A j)) →
          μ (⋃ i, A i ∩ F i) ≤ ∑' i, μ (A i) * μ (E i)

end TetrominoDeposition.Shells.Selected
