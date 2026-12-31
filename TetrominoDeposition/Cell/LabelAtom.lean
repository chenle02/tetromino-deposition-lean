/-
Le Chen. Adaptive reassignment on a finite interval of line clocks, with the ranks of the launches
on a ring of L sites (`Ring.sites`, `Ring.anchor`). The competition argument follows the suggestion
described in S:power-competition (Book, Chapter 13), from the Hexagon preprint on planar
first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.FiniteReassignmentTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {d : ℤ} {L : ℕ} [NeZero L] {p : Race} {m : ℕ}
instance (α : unitInterval) : IsProbabilityMeasure (labelLaw L α) := by
  unfold labelLaw
  infer_instance

lemma label_atom (α : unitInterval) (x y : Label L) (e : x.2 = y.2) :
    labelLaw L α {x} = labelLaw L α {y} := by
  obtain ⟨i,a⟩ := x
  obtain ⟨j,b⟩ := y
  change a = b at e
  subst b
  rw [labelLaw, ← singleton_prod_singleton, ← singleton_prod_singleton, Measure.prod_prod,
    Measure.prod_prod,uniformOn_univ,uniformOn_univ]
  simp

lemma label_perm (α : unitInterval) (σ : Equiv.Perm (Fin m → Label L))
    (h : ∀ x i, (σ x i).2 = (x i).2) :
    MeasurePreserving σ (Measure.pi fun _ : Fin m => labelLaw L α)
      (Measure.pi fun _ : Fin m => labelLaw L α) := by
  have hm : Measurable σ := measurable_of_countable _
  refine ⟨hm, Measure.ext_of_singleton fun x => ?_⟩
  have eq : σ ⁻¹' {x} = {σ.symm x} := by
    ext y
    simp [Equiv.eq_symm_apply]
  rw [Measure.map_apply hm (measurableSet_singleton x),eq,Measure.pi_singleton,Measure.pi_singleton]
  refine Finset.prod_congr rfl fun i _ => label_atom _ _ _ ?_
  simpa only [Equiv.apply_symm_apply] using (h (σ.symm x) i).symm

end Competition

end TetrominoDeposition.Cell
