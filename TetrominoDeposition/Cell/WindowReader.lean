/-
Le Chen. Paying for a window chosen from the ordinary list. Book, Chapters 13 and 14. For the
comparison, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.WindowWordsClosure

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

lemma read_three (g : MarkedClocks α P N B) (d : ℤ) (L : ℕ) [NeZero L]
    (hst : s ≤ t) (htT : t ≤ T) (f : List Launch → List Launch → List Launch → Prop) :
    let R := fun a b ω => (windowWord d L (N ω) (B ω) a b).map (decode d)
    MeasurableSet {ω | f (R t T ω) (R s t ω) (R 0 s ω)} := by
  let : MeasurableSpace (List (Label L)) := ⊤
  let : MeasurableSingletonClass (List (Label L)) := ⟨fun _ => trivial⟩
  obtain ⟨mu,mx,mw,_⟩ := (windowWords d L s t T hst htT).2 α Ω P N B g
  let F : Set (List (Label L) × List (Label L) × List (Label L)) :=
    {x | f (x.1.map (decode d)) (x.2.1.map (decode d)) (x.2.2.map (decode d))}
  exact (mu.prodMk (mx.prodMk mw)) (Set.to_countable F).measurableSet

end Competition

end TetrominoDeposition.Cell
