/-
Le Chen. Integrate a finite stopped trial comparison over an independent field. For Chapter
13.
-/
module

public import TetrominoDeposition.Cell.FreshSlot
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell.Retention

variable {δ : unitInterval} {f g : TrialField → ℝ} {J : List Slot}

lemma trial_integral (δ : unitInterval) (F : Trial → ℝ) :
    (∫ u, F u ∂trialLaw δ) =
      ((1-(δ:ℝ)) * (F (false,false) + F (true,false)) +
        (δ:ℝ) * (F (false,true) + F (true,true))) / 2 := by
  unfold trialLaw
  rw [integral_prod F Integrable.of_finite]
  simp only [integral_bernoulliMeasure,smul_eq_mul,unitInterval.coe_half]
  ring

lemma slot_integral (δ : unitInterval) (i : Slot) (F : Trial → ℝ) :
    (∫ y, F (y i) ∂fieldLaw δ) =
      ((1-(δ:ℝ)) * (F (false,false) + F (true,false)) +
        (δ:ℝ) * (F (false,true) + F (true,true))) / 2 := by
  rw [← trial_integral δ F,← integral_map
    ((measurable_pi_apply i).aemeasurable) (measurable_of_countable F).aestronglyMeasurable]
  rw [fieldLaw, Measure.infinitePi_map_eval]

lemma resample_cons (δ : unitInterval) (i : Slot) (J : List Slot) (f : TrialField → ℝ) :
    resample δ (i::J) f = fun x => ∫ y, resample δ J f (freshSlot i (x,y)) ∂fieldLaw δ := by
  funext x
  exact (slot_integral δ i (fun a => resample δ J f (update x i a))).symm

end TetrominoDeposition.Cell.Retention
