/-
Le Chen. A countable choice made on a clock record. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ReadScore
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

open Cell

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}

/-- Enumerate countably many tests. At records with no successful test
use index zero so that the resulting reader is defined everywhere. -/
lemma reads_choose {ι : Type*} [Countable ι] [Nonempty ι] [MeasurableSpace ι]
    {Y : Ω → ClockField} {A : ι → Set Ω} (ha : ∀ i, X.Reads Y (A i)) :
    ∃ f : ClockField → ι, Measurable f ∧
      ∀ᵐ ω ∂X.law, (∃ i, ω ∈ A i) → ω ∈ A (f (Y ω)) := by
  classical
  choose U hU he using ha
  obtain ⟨g,hg⟩ := exists_surjective_nat ι
  let P := fun (a : ClockField) (n : ℕ) => a ∈ U (g n) ∨ a ∉ ⋃ i, U i
  have hp (a : ClockField) : ∃ n, P a n := by
    by_cases h : a ∈ ⋃ i, U i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      obtain ⟨n,rfl⟩ := hg i
      exact ⟨n,.inl hi⟩
    · exact ⟨0,.inr h⟩
  have hm (n : ℕ) : MeasurableSet {a | P a n} :=
    (hU (g n)).union (MeasurableSet.iUnion hU).compl
  let k := fun a => Nat.find (hp a)
  have hk : Measurable k := measurable_find hp hm
  have he' : ∀ᵐ ω ∂X.law, ∀ i, ω ∈ A i ↔ Y ω ∈ U i :=
    ae_all_iff.mpr fun i => he i
  refine ⟨g ∘ k,(measurable_of_countable g).comp hk,?_⟩
  filter_upwards [he'] with ω hω h
  obtain ⟨i,hi⟩ := h
  have hu : Y ω ∈ ⋃ j, U j := mem_iUnion.mpr ⟨i,(hω i).mp hi⟩
  have hP : P (Y ω) (k (Y ω)) := Nat.find_spec (hp (Y ω))
  rcases hP with hmem | hnone
  · exact (hω (g (k (Y ω)))).mpr hmem
  · exact (hnone hu).elim

end TetrominoDeposition.Ages.Diagram
