/-
Le Chen. Exterior cancellation tested on physical clock paths. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripFilmBounds
public import TetrominoDeposition.Cell.StripFilmExterior
public import TetrominoDeposition.Cell.StripCancelVisit

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Graphical

open Chord

theorem stripFilm : StripFilm := by
  intro α ρ _ hc μ
  have ht : MeasurePreserving tape ρ μ := ⟨tape_meas, rfl⟩
  have hμ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff tape_meas.aemeasurable).mpr inferInstance
  have hi : iIndepFun wholeRow μ := film_rows_indep hc
  refine ⟨fun S => ⟨spliceRows S, spliceRows_mp ht hi S, spliceRows_tape S⟩, ?_⟩
  intro T a b ν u W i B _hw hB S F R hr hx he side c z q G V hg hl hG hv hb m J K D E L H
  have hf : ∀ y, OrdConnected (F y) := strip_interval T a b ν W i
  have hE : MeasurableSet E := hr (avoid_visit_meas hf T u)
  have hm : Measurable m := rowLower_meas μ S hg
  have hJ : Measurable J := strip_avoid_meas hr hf hm B T u side c z q
  have hd := film_floor_transfer (B := B) ht hg hJ hm hE (by
    filter_upwards [hx, hG] with f h hgf
    have hp := avoid_compare (X := R (tape f)) T u F side c z q h.1 h.2 (m (tape f) - B)
    dsimp only at hp
    rw [← hgf] at hp
    exact ⟨hp.1, hp.2.1, fun hn => hp.2.2 (not_not.mp hn)⟩)
  have hp := hd.mono fun _ h => h.2
  have hj : Integrable J μ := strip_avoid_int hJ (hl.integrable one_le_two)
    ((rowLower_mem hi S hg hl).integrable one_le_two) (hd.mono fun _ h => h.1)
  have hk : K =ᵐ[μ] J := strip_row_version
    (film_avoid_same ht hi (rowLower_sees μ S G) hx he B u side c z q hJ)
  have hz : pairing μ J D = 0 := strip_pair_zero hi hv hb hj hk
  have hs := strip_pair_sub (stripDiff_meas μ W hv i) (stripDiff_bound hi W hb i)
    (hl.integrable one_le_two) hj hz
  exact ⟨hE, hJ, hj, rowMean_meas μ S hJ, rowMean_sees μ S J, hk, hz, hs, hp,
    strip_visit_weight hi hB hg hl hv hb hE hj W i hs hp⟩

end TetrominoDeposition.Cell
