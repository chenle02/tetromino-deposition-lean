/-
Le Chen. The physical middle law at the deterministic cut. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleMiddleHeights
public import TetrominoDeposition.Endgame.TripleMiddleProduct
public import TetrominoDeposition.Endgame.TripleAssemblyIdentification

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Endgame

open Graphical

open Triple Triple.AtCut

/-- The restarted row and the first pinned output have the product law. -/
theorem tripleMiddle.{u} : TripleMiddle.{u} := by
  intro α Ω _ P _ data ν _ hc hp n g hg X a row ρ μ M
  obtain ⟨ha, hr, hi⟩ := restart hc n hg
  refine ⟨ha, hr, ?_⟩
  have hrow : Measurable row := row_meas hc n hg
  obtain ⟨h, hh, he⟩ := pinned_read data n
  have joint := read_product ν hrow (past_meas hc n) hi hh
  have er : P.map row = ρ := hr.map_eq
  rw [er] at joint
  have hμ : μ = (P.prod ν).map (fun w => h (past data n w.1, w.2)) :=
    Measure.map_congr (Eventually.of_forall he)
  rw [hμ]
  unfold M
  rw [Measure.map_map (measurable_fst.prodMk measurable_profile) (middle_meas hc hrow n)]
  refine (Measure.map_congr ?_).trans joint
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hp] with w hw
  exact Prod.ext rfl ((profile_at_pin (data := data) row n w hw).trans (he w))

end TetrominoDeposition.Endgame
