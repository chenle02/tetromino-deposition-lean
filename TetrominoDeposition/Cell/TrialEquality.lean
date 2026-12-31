/-
Le Chen. Reach of one-cell paths on the line. Book, Chapters 13 and 14. Directions refer to
motion backwards from the output.
-/
module

public import TetrominoDeposition.Cell.CutTimes

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {ι Ω : Type*} [LinearOrder ι]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {A B C D : ι → Set Ω}

lemma cut_union_eq [Countable ι] (ha : cutOrder P A B) (hc : cutOrder P C D)
    (hm : ∀ a, MeasurableSet (A a ∩ B a))
    (hn : ∀ a, MeasurableSet (C a ∩ D a))
    (he : ∀ i j : ι, i ≤ j → P (A i ∩ B j) = P (C i ∩ D j)) :
    P (⋃ i, A i ∩ B i) = P (⋃ i, C i ∩ D i) := by
  rw [all_trials,all_trials]
  refine iSup_congr fun s => ?_
  have hh := trials_mass ha hc hm hn (fun i j h => congrArg ENNReal.toReal (he i j h)) s
  exact ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp hh

lemma stair_meas (s : Time) (k : ℕ) (f : ℕ → ℤ) (t : Time) :
    MeasurableSet {x | stair x s k f t} := by
  induction k generalizing f t with
  | zero => simp [stair]
  | succ k ih =>
    simp only [stair,ofPred_exists]
    exact MeasurableSet.iUnion fun q => (ih _ _).inter
      (measurableSet_lt (measurable_pi_apply _ |>.comp (measurable_pi_apply _))
        (measurable_pi_apply _ |>.comp (measurable_pi_apply _)))

lemma stair_through (x : ClockField) (s : Time) (k : ℕ) (f : ℕ → ℤ)
    {r t : Time} (ht : t ≤ r) :
    stair (through (fun _ => r) x) s k f t ↔ stair x s k f t := by
  induction k generalizing f t with
  | zero => simp [stair]
  | succ k ih =>
    simp only [stair]
    apply exists_congr
    intro q
    have hq := q.property.2.le.trans ht
    rw [ih _ hq]
    simp [through,min_eq_left hq,min_eq_left ht]

end TetrominoDeposition.Cell
