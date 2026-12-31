/-
Le Chen. The mean of the ordinary word depends only on the marked law. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.SplitRest.Integrability

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace TetrominoDeposition.Ring.SplitRest
open Graphical Lift ArcGain

universe u
variable {L : ℕ} [NeZero L]
  {Ω Ω' : Type u} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {α : unitInterval} {N : Ω → Counts} {K : Ω → Cell.Bits}
  {N' : Ω' → Counts} {K' : Ω' → Cell.Bits}

lemma full_le (hm : MarkedClocks α P N K) (hm' : MarkedClocks α Q N' K')
    (hL : 6 ≤ L) (r : Time) (f g : Surface (2*L)) :
    (∫ x, top f g (word (2*L) (N x) (K x) r) ∂P) ≤
      ∫ y, top f g (word (2*L) (N' y) (K' y) r) ∂Q := by
  have hd : fixedOutside (univ : Set (ZMod (2*L))) r [] := by simp [fixedOutside]
  have hp : permitted L (Cell.cellLaw α) ([] : List (Background (2*L))) none :=
    Or.inl ⟨by omega, rfl⟩
  have hx := splitMean L (Cell.cellLaw α) r univ [] hd hp f g
    (channelProb true) (channelProb true) le_rfl
    Ω P N (fun _ _ => true) (rowsFor (2*L) true ∘ K) (endpoint_inputs _ true hm)
    Ω' Q N' (fun _ _ => true) (rowsFor (2*L) true ∘ K') (endpoint_inputs _ true hm')
  simpa only [Function.comp_apply, full_word] using hx.2.2.2.2

lemma full_eq (hm : MarkedClocks α P N K) (hm' : MarkedClocks α Q N' K')
    (hL : 6 ≤ L) (r : Time) (f g : Surface (2*L)) :
    (∫ x, top f g (word (2*L) (N x) (K x) r) ∂P) =
      ∫ y, top f g (word (2*L) (N' y) (K' y) r) ∂Q :=
  le_antisymm (full_le hm hm' hL r f g) (full_le hm' hm hL r f g)

end TetrominoDeposition.Ring.SplitRest
