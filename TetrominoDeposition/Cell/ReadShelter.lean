/-
Le Chen. Summing the gains over a deterministic time grid. Book, Chapters 13 and 14. For the
comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by Scott
Armstrong. -/
module

public import TetrominoDeposition.Cell.GridGainTarget
public import TetrominoDeposition.Cell.ExitProbability
public import TetrominoDeposition.Graphical.Selection

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {n : Counts} {α : unitInterval}
  {d : ℤ} {L : ℕ} [NeZero L] {s t T : Time}
  {r m i : ℕ} {y j : ℤ} {u b : ℝ}

omit [IsProbabilityMeasure P] in
lemma site_load_meas (h : Clocks P N) (s t : Time) (I : Finset ℤ) :
    Measurable (fun ω => ∑ i ∈ I, (N ω i t - N ω i s)) :=
  Finset.measurable_fun_sum _ fun i _ => delta_meas h i s t

omit [IsProbabilityMeasure P] in
lemma sheltered_meas (h : Clocks P N) (s t : Time) (j : ℤ) (m : ℕ) :
    MeasurableSet {ω | sheltered (N ω) s t j m} := by
  have he (i : ℤ) : MeasurableSet {ω | N ω i t = N ω i s} :=
    measurableSet_eq_fun h.1.eval.eval h.1.eval.eval
  simp only [sheltered,Set.ofPred_exists,Set.ofPred_and]
  exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b =>
    (test_const _).inter ((test_const _).inter
      ((he _).inter ((he _).inter ((he _).inter ((he _).inter
        (measurableSet_le (site_load_meas h _ _ _) measurable_const))))))

omit [IsProbabilityMeasure P] in
lemma small_meas (h : Clocks P N) (T : Time) (r m : ℕ) :
    MeasurableSet {ω | smallWindows (N ω) T r m} := by
  simp only [smallWindows,Set.ofPred_forall]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => sheltered_meas h _ _ _ _

lemma supplied_event (g : MarkedClocks α P N B) (d : ℤ) (L : ℕ) [NeZero L] (T : Time)
    (S : List Launch → Prop) :
    MeasurableSet {ω | S (supplied d L (N ω) (B ω) T)} := by
  classical
  let F := fun w => if S w then (1:ℝ) else 0
  have he : {ω | S (supplied d L (N ω) (B ω) T)} =
      (fun ω => F (supplied d L (N ω) (B ω) T)) ⁻¹' {1} := by
    ext ω
    by_cases e : S (supplied d L (N ω) (B ω) T) <;> simp [F,e]
  rw [he]
  exact supplied_meas g d L T F (measurableSet_singleton _)

end Competition

end TetrominoDeposition.Cell
