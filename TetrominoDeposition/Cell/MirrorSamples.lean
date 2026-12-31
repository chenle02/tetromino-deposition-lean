module

public import TetrominoDeposition.Cell.MirrorBins
public import TetrominoDeposition.Cell.SampleRead

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

variable {ι : Type} (g : Bins ι) (a : Time)

lemma mirror_samples (h : MarkedClocks α P N B) (J : Finset Sample) :
    P.map (fun ω => J.restrict (flatField (mirror a (clocksOf N B ω)))) =
      P.map (fun ω => J.restrict (flatField (through (fun _ => a) (clocksOf N B ω)))) := by
  obtain ⟨S,m,G,f,hf⟩ := read_samples J
  have e := ((mirror_bins G a h).comp (measurable_of_countable f)).map_eq
  refine (Measure.map_congr ?_).trans (e.trans (Measure.map_congr ?_))
  · filter_upwards [clock_paths h] with ω hx
    exact (hf _ (mirror_path hx a)).symm
  · filter_upwards [field_paths h] with ω hx
    apply hf
    intro p
    refine ⟨?_, fun _ _ h => (hx p).2 (min_le_min h le_rfl)⟩
    simp [through,(hx p).1]

lemma flat_ext {Y Z : Ω → ClockField} (my : Measurable Y) (mz : Measurable Z)
    (he : ∀ J : Finset Sample, P.map (fun ω => J.restrict (flatField (Y ω))) =
      P.map (fun ω => J.restrict (flatField (Z ω)))) :
    P.map Y = P.map Z := by
  have fy : Measurable (flatField ∘ Y) := Measurable.of_eval fun _ => my.eval.eval
  have fz : Measurable (flatField ∘ Z) := Measurable.of_eval fun _ => mz.eval.eval
  have hp : IsProjectiveLimit (P.map (flatField ∘ Y))
      (fun J : Finset Sample => P.map (fun ω => J.restrict (flatField (Y ω)))) :=
    isProjectiveLimit_map (X := fun q ω => flatField (Y ω) q) fy.aemeasurable
  have eq : P.map (flatField ∘ Y) = P.map (flatField ∘ Z) := by
    apply hp.unique
    intro J
    rw [Measure.map_map (Finset.measurable_restrict J) fz]
    exact (he J).symm
  have mc : Measurable (fun y : Sample → ℕ => curry y) :=
    Measurable.of_eval fun p => Measurable.of_eval fun t => measurable_pi_apply (p,t)
  exact (Measure.map_map mc fy).symm.trans
    ((congrArg (Measure.map (fun y : Sample → ℕ => curry y)) eq).trans (Measure.map_map mc fz))

end TetrominoDeposition.Cell
