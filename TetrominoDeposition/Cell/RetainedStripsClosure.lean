/-
Le Chen. Restricting the covariance to the retained strips. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.RetainedChange

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Chord

theorem retainedStrips : RetainedStrips.{v} := by
  refine ⟨?_,retained_count⟩
  intro α Ω _ P _ N M hc μ W K B V G _hw _hb hv hb hz _hg hg S D H G' Δ e
  have hm := record_meas (cell_inputs hc)
  have hp : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hi : iIndepFun wholeRow μ := whole_push hc
  have hf : MeasurePreserving Prod.fst (μ.prod μ) μ := measurePreserving_fst
  have hΔ : MemLp Δ 2 (μ.prod μ) :=
    (hg.comp_measurePreserving hf).sub (hg.comp_measurePreserving (select_mp hi S))
  let A := throughStrip W K
  let C := throughStrip W (-(K:ℤ)-1)
  have hca : C ⊆ A := through_mono W (by omega)
  have ht : H = V - rowBand μ A C V := by
    rw [show rowBand μ A C V = _ from (retained_tel μ V W K).symm]
    rfl
  have hu : MemLp H 2 μ := by
    rw [ht]
    exact row_mem (hv.sub (band_meas μ A C hv)) (residual_bound hi A C hb)
  have hr : (∫ x, H x^2 ∂μ) ≤ ∫ x, V x^2 ∂μ := by
    rw [ht]
    exact band_energy hi hca hv hb
  have he : e = pairing (μ.prod μ) Δ (H ∘ Prod.fst) := by
    unfold e D
    rw [ht,retained_sum hi W K hv hb hg]
    exact retained_change hi (retained_subset W K) (retained_left W K) hv hb hz hg
  refine ⟨hΔ,hu,fun _ ho => retained_zero hi hg hv hb W ho,hr,he,?_⟩
  rw [he]
  exact retained_cost hΔ hu hr

end TetrominoDeposition.Cell
