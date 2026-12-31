/-
Le Chen. Summing the gains over a deterministic time grid. Book, Chapters 13 and 14. For the
comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by Scott
Armstrong. -/
module

public import TetrominoDeposition.Cell.ReadShelter
public import TetrominoDeposition.Cell.SlicePayment

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Competition

universe v

theorem gridGain : GridGain.{v} := by
  intro T hT
  refine ⟨(slice_width hT).1,(slice_width hT).2,?_⟩
  intro d L _ α Ω _ P _ N B g y hy u b δ r m X E G
  have hp := supplied_event g d L T (margin y u b δ)
  have hg : MeasurableSet G := supplied_event g d L T (netGain y u b δ)
  have he : MeasurableSet E := hp.inter ((supplied_event g d L T
    (fun w => nearChange y u r (keepOrdinary w))).inter (small_meas g.1 T r m))
  let F := priceSlice d L y u b δ m T N B
  obtain ⟨C,hc,ha,hr⟩ := regular_subset g.1
  refine ⟨he,hg,sum_slices (F:=F) hc ha hg ?_ ?_ ?_ (pair_nonneg _ _ _)
    (price_slice g hT d L hy u b δ m)⟩
  · intro i
    obtain ⟨hs,ht,_⟩ := slice_bounds hT i.isLt
    exact hp.inter (read_three g d L hs ht (shortTurn y u m))
  · rintro ω ⟨⟨hp,hn,hw⟩,hω⟩
    obtain ⟨i,hi⟩ := find_slice hT (hr ω hω) (B ω) hw hn
    exact Set.mem_iUnion.mpr ⟨i,hp,hi⟩
  · intro i j ω hω hi hj
    exact Fin.ext (inSlice.unique hT (hr ω hω) i.isLt j.isLt hi.2 hj.2)

end TetrominoDeposition.Cell
