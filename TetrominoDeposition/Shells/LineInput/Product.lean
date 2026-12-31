/-
Le Chen. The product of the original probability spaces. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.LineInput.Series
public import TetrominoDeposition.Shells.ReaderTarget

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells.LineInput

open Graphical

open MeasureTheory Filter
universe u

/-- The simultaneous event from the two physical searches on each sample.
All quantifiers over layer pairs and optional decisions are inside this event. -/
lemma stored_pair {α : unitInterval} {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Cell.Bits}
    (h : MarkedClocks α P N B) :
    let f := Cell.stored N B
    ∀ᵐ w ∂P.prod P, RegularAxis (f w.1, f w.2) ∧ FiniteSearch (f w.1, f w.2) := by
  have hall := (Cell.twoSearches.2 Ω P N h.1).2
  have h₁ := (Measure.quasiMeasurePreserving_fst (ν := P)).ae hall
  have h₂ := (Measure.quasiMeasurePreserving_snd (μ := P)).ae hall
  intro f
  filter_upwards [h₁,h₂] with w hL hR
  obtain ⟨hn,he,_⟩ := hL
  obtain ⟨hm,hf,_⟩ := hR
  exact ⟨regular_pair (k := B w.1) (l := B w.2) hn.1 hm.1,
    finite_pair (k := B w.1) (l := B w.2) hn.1 hm.1 he hf⟩

end TetrominoDeposition.Shells.LineInput
