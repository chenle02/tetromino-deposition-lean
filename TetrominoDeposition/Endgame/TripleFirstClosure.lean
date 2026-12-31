/-
Le Chen. The row law is chosen before either starting profile. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleFirstCoupling

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Endgame

open Triple.FirstInterval

/-- One clock reader at all ages, also when the scale bound has yet to hold. -/
theorem tripleFirst.{u} : TripleFirst.{u} := by
  intro θ S _ P _ data hc hb
  refine ⟨rows data, ?_⟩
  intro ρ
  constructor
  · intro n
    have hm := (rows_meas hc n).aemeasurable (μ := P)
    exact ⟨hm, (Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance, reads_ae hc n⟩
  · intro μ _ hx hl out
    constructor
    · intro n
      have hm := (pinned_meas hc n).aemeasurable (μ := P.prod μ)
      exact (Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance
    · exact fun _ ht _ _ hd he => coupling hc hb hx hl ht hd he

end TetrominoDeposition.Endgame
