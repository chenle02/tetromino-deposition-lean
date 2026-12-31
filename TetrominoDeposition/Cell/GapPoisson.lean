/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.GapOrder
public import TetrominoDeposition.Cell.Uncoloured

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention

variable {O D : ParentHistory} {n : Counts} {z : Slot} {l : List Slot}
  {r T v : Time} {i : ℤ} {w : Set Time} {u : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B R : Ω → Bits} {α β δ : unitInterval}

lemma gapOrder.independent (g : gapOrder O r T l)
    (h : MarkedClocks α P N B) (i : ℤ) (hv : lastVisit O r T l ≤ v) :
    IndepFun (fun ω => N ω i v - N ω i (lastVisit O r T l))
      (fun ω => gapCount O r T l (N ω)) P := by
  let a := lastVisit O r T l
  have hm : Measurable fun n : Counts => n i (v-a) := (measurable_pi_apply i).eval
  have he := (uncolour_law (cell_inputs h) a).1.symm.comp hm (gapCount_meas O r T l)
  have h₁ : (fun n : Counts => n i (v-a)) ∘ (elapsed a ∘ N) =
      fun ω => N ω i v - N ω i a := by
    funext ω
    exact congrArg (fun t => N ω i t - N ω i a) (add_tsub_cancel_of_le hv)
  have h₂ : gapCount O r T l ∘ (spent a ∘ N) = fun ω => gapCount O r T l (N ω) :=
    funext fun ω => g.past le_rfl _
  rw [h₁,h₂] at he
  exact he

lemma gapOrder.poisson (g : gapOrder O r T l) (h : MarkedClocks α P N B) :
    HasLaw (fun ω => gapCount O r T l (N ω)) (poissonMeasure (lastVisit O r T l - r)) P := by
  induction l with
  | nil =>
    have e := h.1.2.2.2.2 0 r r le_rfl
    simp only [tsub_self] at e
    simpa only [lastVisit,gapCount,tsub_self] using e
  | cons z l ih =>
    have hl := (g.1.independent h z.1 g.2.le).hasLaw_add_poissonMeasure
      (h.1.2.2.2.2 z.1 _ _ g.2.le) (ih g.1)
    rw [tsub_add_tsub_cancel g.2.le g.1.lower] at hl
    exact hl

end TetrominoDeposition.Cell
