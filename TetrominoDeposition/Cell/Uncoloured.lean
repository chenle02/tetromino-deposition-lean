/-
Le Chen. The deterministic cut in the line model. Book, Chapters 2 and 4.
-/
module

public import TetrominoDeposition.Cell.Elapsed
public import TetrominoDeposition.Cell.FreshClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark}

/-- Regard every launch as belonging to the true channel. This applies
the proved two-stream restart without changing the input space. -/
lemma all_true (h : Inputs μ P N B) :
    MarkedClocks 1 P N (fun _ _ => true) := by
  refine ⟨h.1,measurable_const,indepFun_const_right _ _,
    h.2.2.2.1.comp (fun _ _ => true) (fun _ => measurable_const),?_⟩
  intro j
  refine ⟨aemeasurable_const,?_⟩
  simp [Measure.map_const,bernoulliMeasure_one]

def uncolour (y : ClockField) : Counts := fun i => y (i,true)

lemma uncolour_meas : Measurable uncolour := by unfold uncolour; fun_prop

lemma uncolour_true (n : Counts) : uncolour (fieldOf n (fun _ => true)) = n := by
  funext i t
  simp [uncolour,fieldOf,stream,splitAt,splitCount,hits]

lemma uncolour_law (h : Inputs μ P N B) (a : Time) :
    IndepFun (spent a ∘ N) (elapsed a ∘ N) P ∧ IdentDistrib (elapsed a ∘ N) N P P := by
  let x := clocksOf N (fun _ _ => true)
  have eq : uncolour ∘ x = N := funext fun ω => uncolour_true (N ω)
  have h₁ := (restart_independent (all_true h) (fun _ => a)).comp uncolour_meas uncolour_meas
  have h₂ := (restart_law (all_true h) (fun _ => a)).comp uncolour_meas
  change IndepFun (spent a ∘ (uncolour ∘ x)) (elapsed a ∘ (uncolour ∘ x)) P at h₁
  change IdentDistrib (elapsed a ∘ (uncolour ∘ x)) (uncolour ∘ x) P P at h₂
  rw [eq] at h₁ h₂
  exact ⟨h₁,h₂⟩

end TetrominoDeposition.Cell
