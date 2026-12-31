/-
Le Chen. Two reserved events in a specified gap of a sublist. Book, Chapter 13. For the competition
argument, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.WindowFiber
public import TetrominoDeposition.Cell.TrialLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {n : Counts} {α : unitInterval}
  {d : ℤ} {L : ℕ} [NeZero L] {s t T : Time}
  {K : Ω → Time → ℕ} {X : Ω → ℕ → Label L} {U V W : List (Label L)}

lemma block_law (L : ℕ) [NeZero L] (h : MarkedClocks α P N B)
    (hst : s ≤ t) (htT : t ≤ T) (U V W : List (Label L)) :
    let K := combined L ∘ N
    let X := fun ω => labelStream (chosen L (N ω)) (B ω)
    let F := fun a b ω => takeWindow (K ω) (X ω) a b
    P.real {ω | F t T ω = U ∧ F s t ω = V ∧ F 0 s ω = W} =
      wordMass α (T-t) U * wordMass α (t-s) V * wordMass α s W := by
  intro K X F
  obtain ⟨hx,hi⟩ := label_joint L h
  let D := countTriple W.length V.length U.length
  let Y := U ++ V ++ W
  have he : {ω | F t T ω = U ∧ F s t ω = V ∧ F 0 s ω = W} =ᵐ[P]
      ((incrementTriple s t T ∘ K) ⁻¹' {D} ∩ (back Y.length ∘ X) ⁻¹' {Y.get}) := by
    filter_upwards [regular_ae h.1] with ω hn
    have hz : K ω 0 = 0 := Finset.sum_eq_zero fun i _ => (hn i.val).1
    exact window_fiber (K ω) (X ω) (Ring.total_mono L hn) hz hst htT U V W
  have hind : IndepFun (incrementTriple s t T ∘ K) (back Y.length ∘ X) P :=
    hi.comp (triple_meas s t T) (back_meas Y.length)
  rw [measureReal_congr he, independent_test hind (measurableSet_singleton _)
    (measurableSet_singleton _)]
  have hm := three_counts L (cell_inputs h).1 hst htT W.length V.length U.length
  rw [show P.real ((incrementTriple s t T ∘ K) ⁻¹' {D}) = _ from hm,word_atom hx]
  unfold Y
  rw [labelWeight.append,labelWeight.append,← word_mass_factor,← word_mass_factor,
    ← word_mass_factor]
  ring

end Competition

end TetrominoDeposition.Cell
