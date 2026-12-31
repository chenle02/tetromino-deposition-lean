/-
Le Chen. The deterministic cut in the line model. Book, Chapters 2 and 4.
-/
module

public import TetrominoDeposition.Cell.Elapsed

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

def consumed (c : ℤ → ℕ) (b : Marks) : Marks :=
  fun p => if p.2 < c p.1 then b p else (19,false)

def unusedIndex (c : ℤ → ℕ) (p : ℤ × ℕ) : ℤ × ℕ := (p.1,c p.1 + p.2)

def unused (c : ℤ → ℕ) (b : Marks) : Marks := fun p => b (unusedIndex c p)

lemma unused_inj (c : ℤ → ℕ) : Injective (unusedIndex c) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ e
  simp only [unusedIndex,Prod.mk.injEq] at e
  obtain ⟨rfl,e⟩ := e
  rw [add_left_cancel e]

lemma consumed_meas (c : ℤ → ℕ) : Measurable (consumed c) := by
  refine Measurable.of_eval fun p => ?_
  unfold consumed
  split
  · exact measurable_pi_apply p
  · exact measurable_const

lemma unused_meas (c : ℤ → ℕ) : Measurable (unused c) :=
  Measurable.of_eval fun p => measurable_pi_apply (unusedIndex c p)

lemma resume_meas (a : Time) : Measurable (resumeAt a) := by
  refine ((elapsed_meas a).comp measurable_fst).prodMk (Measurable.of_eval fun p => ?_)
  have e : Measurable (fun z : Marks × ℕ => z.1 (p.1,z.2 + p.2)) :=
    measurable_from_prod_countable_left fun k => measurable_pi_apply (p.1,k+p.2)
  exact e.comp (measurable_snd.prodMk (measurable_fst.eval.eval (a := a) (g := fun z :
    Counts × Marks => z.1 p.1)))

end TetrominoDeposition.Cell
