/-
Le Chen. Adaptive reassignment on a finite interval of line clocks, with the ranks of the launches
on a ring of L sites (`Ring.sites`, `Ring.anchor`). The competition argument follows the suggestion
described in S:power-competition (Book, Chapter 13), from the Hexagon preprint on planar
first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.BackwardLabels

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {d : ℤ} {L : ℕ} [NeZero L] {p : Race}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {K : Ω → ℕ} {X : Ω → ℕ → Label L}
omit [IsProbabilityMeasure P] in
lemma back_section (hx : Ring.IID P (labelLaw L α) X)
    (m : ℕ) (f : List (Label L) → ℝ) :
    (P.map X).map (fun x => readAt f (m,x)) =
      (Measure.pi fun _ : Fin m => labelLaw L α).map (fun v => f (List.ofFn v)) := by
  let g := fun v : Fin m → Label L => f (List.ofFn v)
  have eq : (fun x => readAt f (m,x)) = g ∘ back m := by
    funext x
    simp only [g,comp_apply,back_list,readAt]
  rw [eq, ← Measure.map_map (measurable_of_countable g) (back_meas m),
    Measure.map_map (back_meas m) hx.1, (back_law hx m).map_eq]

omit [IsProbabilityMeasure P] in
lemma word_section (d : ℤ) (p : Race) (hx : Ring.IID P (labelLaw L α) X)
    (m : ℕ) (F : List Letter → ℝ) :
    (P.map X).map (fun x => readAt (fun w => F (moved d L p (w.map (decode d)))) (m,x)) =
      (P.map X).map (fun x => readAt (fun w => F (w.map (locateLabel d))) (m,x)) := by
  obtain ⟨σ,hs,hp⟩ := (reassignment L d).2.2 p m
  let g := fun x : Fin m → Label L => F ((List.ofFn x).map (locateLabel d))
  rw [back_section hx,back_section hx]
  have eq : (fun x : Fin m → Label L => F (moved d L p ((List.ofFn x).map (decode d)))) = g ∘ σ := by
    funext x
    simp only [g,comp_apply,(hs x).1]
  rw [eq, ← Measure.map_map (measurable_of_countable g) (hp α).measurable, (hp α).map_eq]

end Competition

end TetrominoDeposition.Cell
