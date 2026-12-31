module

public import TetrominoDeposition.Cell.InsertTarget
public import TetrominoDeposition.Cell.FreshClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

lemma insert_meas (p : Tag) : Measurable (fun z : Time × ClockField => insertAt p z.1 z.2) := by
  refine Measurable.of_eval fun q => Measurable.of_eval fun t => ?_
  unfold insertAt
  have m : Measurable (fun z : Time × ClockField => z.2 q t) := by fun_prop
  refine m.add (Measurable.ite ?_ measurable_const measurable_const)
  by_cases hp : p = q
  · simpa [hp] using (measurableSet_le (measurable_fst (β := ClockField))
      (measurable_const (a := t)))
  · simp [hp]

def oneBin (p : Tag) (a b : Time) (q : Tag) : Set Time :=
  if p = q then Ioc a b else ∅

def exterior (p : Tag) (a b : Time) :=
  region (fun q => (oneBin p a b q)ᶜ)

def binCount (p : Tag) (a b : Time) (x : ClockField) := x p b - x p a

lemma exterior_meas (p : Tag) (a b : Time) : Measurable (exterior p a b) :=
  region_meas _

lemma binCount_meas (p : Tag) (a b : Time) : Measurable (binCount p a b) :=
  by unfold binCount; fun_prop

lemma exterior_indep (h : MarkedClocks α P N B) (p : Tag) {a b : Time} (hab : a ≤ b) :
    IndepFun (binCount p a b ∘ clocksOf N B) (exterior p a b ∘ clocksOf N B) P := by
  have he : binCount p a b = (fun y : Observation → ℕ => y (p,a,b)) ∘
      region (oneBin p a b) := by
    funext x
    simp [binCount,region,oneBin,hab]
  rw [he]
  exact (region_pair h _ _ (fun _ => disjoint_compl_right)).comp
    (measurable_pi_apply (p,a,b)) measurable_id

end TetrominoDeposition.Cell
