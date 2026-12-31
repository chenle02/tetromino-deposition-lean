/-
Le Chen. Adaptive reassignment on a finite interval of line clocks, with the ranks of the launches
on a ring of L sites (`Ring.sites`, `Ring.anchor`). The competition argument follows the suggestion
described in S:power-competition (Book, Chapter 13), from the Hexagon preprint on planar
first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.ReassignmentClosure
public import TetrominoDeposition.Cell.FiniteReassignmentTarget
public import Mathlib.Data.Fin.Rev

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
def back (m : ℕ) (x : ℕ → Label L) : Fin m → Label L := fun i => x i.rev.val

omit [NeZero L] in
lemma back_list (m : ℕ) (x : ℕ → Label L) :
    List.ofFn (back m x) = ((List.range m).map x).reverse := by
  apply List.ext_getElem
  · simp
  intro i h₁ h₂
  simp [List.getElem_reverse,back,Fin.rev, Nat.sub_sub, Nat.add_comm]

omit [NeZero L] in
lemma back_meas (m : ℕ) : Measurable (back (L := L) m) :=
  Measurable.of_eval fun i => measurable_pi_apply i.rev.val

omit [IsProbabilityMeasure P] in
lemma back_law (h : Ring.IID P (labelLaw L α) X) (m : ℕ) :
    HasLaw (back m ∘ X) (Measure.pi fun _ : Fin m => labelLaw L α) P := by
  have hi : iIndepFun (fun j : Fin m => fun ω => X ω j.rev.val) P :=
    h.2.1.precomp (g := fun j : Fin m => j.rev.val)
      (Fin.val_injective.comp Fin.rev_involutive.injective)
  exact hi.hasLaw_pi (fun j => h.2.2 j.rev.val)

/-- Test the reversed finite list without any list measure on the test domain. -/
def readAt (f : List (Label L) → ℝ) (q : ℕ × (ℕ → Label L)) :=
  f (((List.range q.1).map q.2).reverse)

lemma readAt_meas (f : List (Label L) → ℝ) : Measurable (readAt f) := by
  refine measurable_from_prod_countable_right fun m => ?_
  let g := fun v : Fin m → Label L => f (List.ofFn v)
  simpa only [g,comp_def,back_list,readAt] using (measurable_of_countable g).comp (back_meas m)

end Competition

end TetrominoDeposition.Cell
