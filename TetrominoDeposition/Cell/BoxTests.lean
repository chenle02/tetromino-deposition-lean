/-
Le Chen. Chronological decisions in a finite box of candidate launches. Book, Chapter 13.
-/
module

public import TetrominoDeposition.Cell.BoxOrder

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention

variable {p : ParentHistory} {n : Counts} {K L : Bits} {r T v : Time}
  {u : ℝ} {J A D : List Slot} {z : Slot} {Λ : Finset ℤ}
  {x : TrialField} {δ : unitInterval}

lemma candidates_meas : Measurable candidates :=
  Measurable.of_eval fun i => Measurable.of_eval fun v =>
    (measurable_pi_apply (2*v)).comp (measurable_pi_apply i)

lemma time_tests (T : Time) (J : List Slot) :
    MeasurableSet {n | J.Pairwise (fun i j => stamp (candidates n) T i < stamp (candidates n) T j)} := by
  induction J with
  | nil => simp
  | cons z J ih =>
    simp only [List.pairwise_cons,ofPred_and]
    exact (test_forall fun i => test_imp (test_const (i ∈ J))
      (measurableSet_lt (stamp_measurable candidates_meas T z)
        (stamp_measurable candidates_meas T i))).inter ih

lemma box_tests (Λ : Finset ℤ) (r T : Time) (z : Slot) :
    MeasurableSet {n | inBox Λ r T n z} := by
  have hm (t : Time) : Measurable fun n => candidates n z.1 t :=
    (measurable_pi_apply t).comp ((measurable_pi_apply z.1).comp candidates_meas)
  exact (test_const _).inter ((measurableSet_le (hm r) measurable_const).inter
    (measurableSet_lt measurable_const (hm T)))

lemma chronology_test (Λ : Finset ℤ) (r T : Time) (J : List Slot) :
    MeasurableSet {n | chronology Λ r T n J} := by
  refine MeasurableSet.inter (test_forall fun z => ?_) (time_tests T J)
  by_cases h : z ∈ J
  · simpa only [h,true_iff] using box_tests Λ r T z
  · simp only [h,false_iff]
    exact (box_tests Λ r T z).compl

end TetrominoDeposition.Cell
