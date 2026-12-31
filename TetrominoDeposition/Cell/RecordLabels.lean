/-
Le Chen. Paying for a window chosen from the ordinary list. Book, Chapters 13 and 14. For the
comparison, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.GapLabels

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {d : ℤ} {L : ℕ} [NeZero L] {s t T : Time}
  {U W X A D V : List (Label L)} {p : ℤ → Bool} {J : GapTag}
  {y : ℤ} {u b : ℝ} {m : ℕ}

namespace GapTag.Labels

variable {R S : List (Label L)}

lemma choose (h : J.Labels d U W A D V)
    (g : J.chosen (R.map (decode d)) (X.map (decode d)) (S.map (decode d))) :
    (R = U ∧ S = W ∧ outsidePart (mask d J.part) X = V) ∧
      eraseSite (lastLabel L) (withinPart (mask d J.part) X) = A ++ D := by
  refine ⟨⟨decode_cancel (g.1.trans h.before.symm),
    decode_cancel (g.2.1.trans h.after.symm),decode_cancel (d:=d) ?_⟩,
    decode_cancel (d:=d) ?_⟩
  · rw [outside_decode,g.2.2.2,h.outside]
  · rw [erased_decode,g.2.2.1,List.map_append,h.front,h.back]
    simp [inside,liftWord]

lemma insert (h : J.Labels d U W A D V)
    (g : (R = U ∧ S = W ∧ outsidePart (mask d J.part) X = V) ∧
      ∃ e : Bool, withinPart (mask d J.part) X =
        A ++ (lastLabel L,e)::(lastLabel L,true)::D) :
    J.success (R.map (decode d)) (X.map (decode d)) (S.map (decode d)) := by
  obtain ⟨⟨rfl,rfl,hv⟩,e,he⟩ := g
  refine ⟨h.before,h.after,⟨e,?_⟩,?_⟩
  · rw [← inside_decode,he,List.map_append,h.front,List.map_cons,List.map_cons,
      h.back,last_decode,last_decode]
  · have eq := outside_decode X d J.part
    rw [hv,h.outside] at eq
    simpa only [lift_keep] using congrArg keepOrdinary eq.symm

end GapTag.Labels

end Competition

end TetrominoDeposition.Cell
