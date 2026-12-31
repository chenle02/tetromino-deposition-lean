module

public import TetrominoDeposition.Cell.ReflectedBins
public import TetrominoDeposition.Cell.Mirror

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

variable {ι : Type} (g : Bins ι) (a : Time)

lemma Bins.identical (h : MarkedClocks α P N B) :
    IdentDistrib ((g.reflected a).counts ∘ clocksOf N B)
      ((g.clipped a).counts ∘ clocksOf N B) P P := by
  refine independent_family ((g.reflected a).independent h) ((g.clipped a).independent h)
    (fun _ => ((g.reflected a).meas.comp (clocks_meas h)).eval)
    (fun _ => ((g.clipped a).meas.comp (clocks_meas h)).eval) ?_
  intro i
  refine (stream_law h (g.tag i).1 (g.tag i).2 ((g.reflected a).le i)).map_eq.trans ?_
  simp only [reflected, reflected_length a (g.le i)]
  exact (stream_law h (g.tag i).1 (g.tag i).2 ((g.clipped a).le i)).map_eq.symm

lemma clock_paths (h : MarkedClocks α P N B) :
    ∀ᵐ ω ∂P, ClockPaths (clocksOf N B ω) := by
  filter_upwards [regular_ae h.1] with ω hr
  intro p
  have hh := (decomposition _ hr (B ω) |>.2 p.2).1 p.1
  exact ⟨hh.1, hh.2.1, hh.2.2.1⟩

lemma quiet_read (h : MarkedClocks α P N B) (p : Tag) :
    ∀ᵐ ω ∂P, openCount (clocksOf N B ω p) a = clocksOf N B ω p a := by
  filter_upwards [clock_paths h,quiet_at h.1 p.1 a,regular_ae h.1] with ω hx hq hr
  rw [open_read (hx p).1 (hx p).2.1]
  rcases (show 0 ≤ a from bot_le).eq_or_lt with ha|ha
  · subst a
    exact leftLim_eq_of_isBot (fun _ => bot_le)
  exact ((hx p).2.1.leftLim_le le_rfl).antisymm (le_of_not_gt fun hlt =>
    hq (((stream_ring hr (B ω) p.2).mp ⟨ha,hlt⟩).1))

end TetrominoDeposition.Cell
