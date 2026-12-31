/- Le Chen. IV.3, all layers and all realizations. Book, Chapters 16 and 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.Free.Ordinary
public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.Free.Rates
public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.Free.Uniform

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings

open Graphical Shells Shells.Diameter Mix.Shell

universe u

/-- Choose rates on the common clock law before the time, the source list
and the clock realization. Use a measurable envelope only after transfer. -/
theorem freeDiameterFromCut : FreeDiameterFromCut.{u} := by
  intro cut slab motion g S hg hs D κ hD hκ
  obtain ⟨d,hd⟩ := exists_between (lt_min hs.a_pos (show (0:ℝ) < 1/4 by norm_num))
  have hJ : 1 ≤ D/κ+1 := le_add_of_nonneg_left (div_nonneg (zero_le_one.trans hD) hκ.1.le)
  have he := mul_pos hκ.1 (power_pos hs hd).2.2.2.1
  have ha := add_pos (mul_pos hκ.1 (zero_lt_one.trans_le (loss_ge hJ))) zero_lt_one
  by_cases h : Nonempty (Ages.Diagram ClockSpace.{u})
  · obtain ⟨X⟩ := h
    let Y := onClocks (Free.diagram X.clocks.1)
    have ho := Free.ordinary slab motion g S hg hs D κ _ _ hD hκ he ha Y.clocks.1
    obtain ⟨δ,C,T₀,hδ,hC,ht,hb⟩ := Free.single_law cut hg hs hD hκ hd Y.clocks.1 ho
    refine ⟨δ,C,T₀,hδ,hC,ht,?_⟩
    intro T hT A hA Ω _ P _ N hn
    exact Free.clean ((Free.transfer X.clocks.1 hn _).trans (hb T hT A hA))
  · refine ⟨1,1,1,zero_lt_one,zero_lt_one,le_rfl,?_⟩
    intro T hT A hA Ω _ P _ N hn
    exact (h ⟨onClocks (Free.diagram hn)⟩).elim

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings
