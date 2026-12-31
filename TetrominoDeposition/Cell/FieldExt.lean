module

public import TetrominoDeposition.Cell.ObservationTest
public import TetrominoDeposition.Cell.Sites

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

def snapshot (x : ClockField) (t : Time) (p : Tag) := x p t

lemma snapshot_meas : Measurable snapshot := by unfold snapshot; fun_prop

/-- Equality on sets that observe all tags at finitely many times
determines a measure on the whole field. Only one side needs to be
known finite beforehand. -/
lemma field_ext {μ ν : Measure ClockField} [IsFiniteMeasure μ]
    (h : ∀ (s : Finset Time) (D : Set ClockField), MeasurableSet D → Sees s D → μ D = ν D) :
    μ = ν := by
  have hm : IsProjectiveLimit (μ.map snapshot)
      (fun s : Finset Time => μ.map fun x => s.restrict (snapshot x)) :=
    isProjectiveLimit_map (X := fun t x => snapshot x t) snapshot_meas.aemeasurable
  have he : μ.map snapshot = ν.map snapshot := by
    apply hm.unique
    intro s
    have m : Measurable (fun x => s.restrict (snapshot x)) :=
      (Finset.measurable_restrict s).comp snapshot_meas
    rw [Measure.map_map (Finset.measurable_restrict s) snapshot_meas]
    apply Eq.symm
    ext D hD
    rw [Measure.map_apply m hD, Measure.map_apply ((Finset.measurable_restrict s).comp
      snapshot_meas) hD]
    refine h s _ (m hD) ?_
    intro x y hxy
    have ee : s.restrict (snapshot x) = s.restrict (snapshot y) :=
      funext fun t => funext fun p => hxy p t t.property
    exact iff_of_eq (congrArg (· ∈ D) ee)
  let g (y : Time → Tag → ℕ) (p : Tag) (t : Time) := y t p
  have mg : Measurable g := by unfold g; fun_prop
  have hh := congrArg (fun m => Measure.map g m) he
  rw [Measure.map_map mg snapshot_meas, Measure.map_map mg snapshot_meas] at hh
  change μ.map id = ν.map id at hh
  simpa only [Measure.map_id] using hh

end TetrominoDeposition.Cell
