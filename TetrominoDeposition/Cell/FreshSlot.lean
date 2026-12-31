/-
Le Chen. Integrate a finite stopped trial comparison over an independent field. For Chapter
13.
-/
module

public import TetrominoDeposition.Cell.RetentionTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell.Retention

variable {δ : unitInterval} {f g : TrialField → ℝ} {J : List Slot}

instance (δ : unitInterval) : IsProbabilityMeasure (fieldLaw δ) := by
  unfold fieldLaw
  infer_instance

def freshSlot (i : Slot) (p : TrialField × TrialField) : TrialField :=
  update p.1 i (p.2 i)

lemma refresh_law (δ : unitInterval) (i : Slot) :
    MeasurePreserving (freshSlot i) ((fieldLaw δ).prod (fieldLaw δ)) (fieldLaw δ) := by
  let μ : Slot → Measure Trial := fun _ => trialLaw δ
  let b := fun p : TrialField × TrialField => fun j => (p.1 j,p.2 j)
  have mb : Measurable b :=
    Measurable.of_eval fun j => measurable_fst.eval.prodMk measurable_snd.eval
  let a := fun j : Slot => fun v : Trial × Trial => if j = i then v.2 else v.1
  have ma (j : Slot) : Measurable (a j) := measurable_of_countable _
  have ha : Measurable fun p : Slot → Trial × Trial => fun j => a j (p j) :=
    Measurable.of_eval fun j => (ma j).comp (measurable_pi_apply j)
  have ea (j : Slot) : ((μ j).prod (μ j)).map (a j) = μ j := by
    by_cases hj : j = i
    · simp only [a,ite_eq_left hj]
      exact measurePreserving_snd.map_eq
    · simp only [a,ite_eq_right hj]
      exact measurePreserving_fst.map_eq
  have he : freshSlot i = (fun p : Slot → Trial × Trial => fun j => a j (p j)) ∘ b := by
    funext p j
    by_cases hj : j = i
    · simp [freshSlot,a,b,hj]
    · simp [freshSlot,a,b,hj]
  rw [he]
  refine ⟨ha.comp mb,?_⟩
  rw [← Measure.map_map ha mb]
  have eb : ((fieldLaw δ).prod (fieldLaw δ)).map b =
      Measure.infinitePi (fun j => (μ j).prod (μ j)) :=
    Measure.infinitePi_prod_infinitePi (ν:=μ) μ
  rw [eb,Measure.infinitePi_map_pi _ ma]
  exact congrArg Measure.infinitePi (funext ea)

end TetrominoDeposition.Cell.Retention
