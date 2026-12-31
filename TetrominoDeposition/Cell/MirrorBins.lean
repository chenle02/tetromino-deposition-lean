module

public import TetrominoDeposition.Cell.ReflectLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

variable {ι : Type} (g : Bins ι) (a : Time)

lemma mirror_count (h : MarkedClocks α P N B) (i : ι) :
    ∀ᵐ ω ∂P, g.counts (mirror a (clocksOf N B ω)) i =
      (g.reflected a).counts (clocksOf N B ω) i := by
  filter_upwards [field_paths h,quiet_read a h (g.tag i),
    quiet_read (a - g.lo i) h (g.tag i),quiet_read (a - g.hi i) h (g.tag i)]
    with ω hx h₀ hl hr
  have hle := (hx (g.tag i)).2 (show a - g.lo i ≤ a from tsub_le_self)
  simp only [Bins.counts,mirror,h₀,hl,hr,Bins.reflected]
  omega

lemma mirror_bins [Fintype ι] (h : MarkedClocks α P N B) :
    IdentDistrib (fun ω => g.counts (mirror a (clocksOf N B ω)))
      (fun ω => g.counts (through (fun _ => a) (clocksOf N B ω))) P P := by
  have he := ae_all_iff.mpr (mirror_count g a h)
  refine ⟨(g.meas.comp ((mirror_at a).comp (clocks_meas h))).aemeasurable,
    (g.meas.comp ((through_meas _).comp (clocks_meas h))).aemeasurable,?_⟩
  exact (Measure.map_congr (he.mono fun ω hω => funext hω)).trans (g.identical a h).map_eq

end TetrominoDeposition.Cell
