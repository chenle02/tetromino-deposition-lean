module

public import TetrominoDeposition.Cell.ShiftSchedule
public import TetrominoDeposition.Cell.Sites

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

lemma restart_samples (h : MarkedClocks α P N B) (p : Tag) (a : Tag → Time)
    (s : Finset Time) :
    P.map (fun ω => s.restrict (restart a (clocksOf N B ω) p)) =
      P.map (fun ω => s.restrict (clocksOf N B ω p)) := by
  obtain ⟨t,h₀,ht,hr⟩ := schedule s
  choose idx he using hr
  let f : (ℕ → ℕ) → s → ℕ := fun x u => reconstruct x (idx u)
  have mf : Measurable f := by unfold f reconstruct; fun_prop
  have g := (shifted_increments h p (a p) ht).comp mf
  refine (Measure.map_congr ?_).trans (g.map_eq.trans (Measure.map_congr ?_))
  · filter_upwards [field_paths h] with ω hω
    funext u
    simp only [comp_apply, f, read_later (hω p).2 (a p) h₀ ht, he]
    rfl
  · filter_upwards [field_paths h] with ω hω
    funext u
    simp only [comp_apply, f, reconstruct_eq h₀ ht (hω p).1 (hω p).2, he]
    rfl

lemma restart_path (h : MarkedClocks α P N B) (p : Tag) (a : Tag → Time) :
    P.map (fun ω => restart a (clocksOf N B ω) p) = P.map (fun ω => clocksOf N B ω p) := by
  have hc := clocks_meas h
  have hp : IsProjectiveLimit (P.map (fun ω => clocksOf N B ω p))
      (fun s : Finset Time => P.map (fun ω => s.restrict (clocksOf N B ω p))) :=
    isProjectiveLimit_map (X := fun t ω => clocksOf N B ω p t) hc.eval.aemeasurable
  apply Eq.symm
  apply hp.unique
  intro s
  have m : Measurable (fun ω => restart a (clocksOf N B ω) p) :=
    ((restart_meas a).comp hc).eval
  rw [Measure.map_map (Finset.measurable_restrict s) m]
  exact restart_samples h p a s

lemma restart_law (h : MarkedClocks α P N B) (a : Tag → Time) :
    IdentDistrib (restart a ∘ clocksOf N B) (clocksOf N B) P P := by
  let f (p : Tag) (x : Time → ℕ) (t : Time) := x (a p + t) - x (a p)
  have mf (p : Tag) : Measurable (f p) := by unfold f; fun_prop
  have hi := channels_independent h
  exact independent_family (hi.comp f mf) hi
    (fun p => (mf p).comp (channel_meas h p.1 p.2)) (fun p => channel_meas h p.1 p.2)
    (fun p => restart_path h p a)

end TetrominoDeposition.Cell
