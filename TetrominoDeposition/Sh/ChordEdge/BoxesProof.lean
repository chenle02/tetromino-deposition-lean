/-
Le Chen. P:sh-chord B1. E:sh-chord-7 through E:sh-chord-10. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Boxes.BoxMean

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge

open Graphical Cell

/-- **P:sh-chord U2, B1.** D, c and C₀ depend only on the jar.
The two fast conclusions are conditional on support at the right edge. -/
theorem boxes.{w} : Boxes.{w} := by
  intro μ _ hμ
  have hd := zero_lt_one.trans_le (Boxes.distance_one hμ)
  refine ⟨Boxes.distance μ,1,Boxes.cost (Boxes.distance μ),hd,one_pos,Boxes.cost_pos _,?_⟩
  intro Ω _ P _ N B h
  have hs := Boxes.sizes hμ h
  have hv := Boxes.travel_tail hμ h
  have hl := Boxes.list_bounds hμ h hs hv hd.le
  have ht := Boxes.tilt_test hμ h
  exact ⟨hs,hv,hl,ht,fun hp => ⟨Boxes.fast_paths hl ht hp, Boxes.fast_boxes h hs hl ht hp⟩⟩

end TetrominoDeposition.Sh.ChordEdge
