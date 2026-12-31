module

public import TetrominoDeposition.Cell.CertificateTarget
public import Mathlib.Data.Set.Finite.Lemmas

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open scoped ENNReal

variable {ι κ : Type} {X : ι → Type}

abbrev Columns (κ : Type) (X : ι → Type) := ∀ i, κ → X i

variable [DecidableEq ι]

/-- Read the chosen row on the separated coordinates. All remaining
columns still supply the base entry to every position. -/
def readRows (base : κ) (s : Finset ι) (y : Columns κ X) (j : κ) (i : ι) :=
  y i (if i ∈ s then j else base)

def matching [∀ i, LinearOrder (X i)] (up : Bool) (A : Set (κ → Certificate X))
    (base : κ) (s : Finset ι) : Set (Columns κ X) :=
  {y | Succeeds up A (readRows base s y)}

omit [DecidableEq ι] in
lemma one_position (base : κ) {c : κ → Certificate X} (h : Separate c) (i : ι) :
    ∃ j : κ, ∀ k, c k i ≠ none → k = j := by
  by_cases e : ∃ j, c j i ≠ none
  · obtain ⟨j,hj⟩ := e
    exact ⟨j,fun k hk => h i k j hk hj⟩
  · exact ⟨base,fun k hk => (e ⟨k,hk⟩).elim⟩

lemma extreme_entry {E : Type} [LinearOrder E] [Fintype E] [Fintype κ]
    (up : Bool) (base : κ) {U : Set (κ → E)} (hu : U.Nonempty) :
    ∃ z ∈ U, ∀ w ∈ U, if up then z base ≤ w base else w base ≤ z base := by
  cases up
  · simpa using Set.exists_max_image U (fun z => z base) (Set.toFinite U) hu
  · simpa using Set.exists_min_image U (fun z => z base) (Set.toFinite U) hu

end TetrominoDeposition.Cell
