/-
Le Chen. Independent moving strips for one interval of marked clocks. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.MakeSlides

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Chord

theorem movingRows : MovingRows.{v} := by
  intro l c ν
  obtain ⟨plan,K,hp,hk⟩ := moving_plan l c ν
  refine ⟨plan,winds_meas _,winds_meas _,fun W _ i x t =>
    integer_strip i x W c ν t,?_⟩
  intro α Ω _ P _ N M hc D μ
  have hm : Measurable D := record_meas (cell_inputs hc)
  have hμ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  obtain ⟨ρ,hρ,hr,J,hj,hd⟩ := build_model hc
  have ht : MeasurePreserving tape ρ μ := by
    apply mp_of_first hj tape_meas
    exact ⟨tape_meas.comp hj.measurable,
      Measure.map_congr (show tape ∘ J =ᵐ[P] D from hd)⟩
  have hf := winds_record_mp hr ht plan
  refine ⟨hf,winds_record_mp hr ht _,?_,fun W _ => strips_indep hc W hf,
    fun S => rows_preserving (whole_push hc) S⟩
  have h := wind_outside hr (d := fun r => ⌊c+ν*r⌋) hk
  filter_upwards [hd,hj.quasiMeasurePreserving.ae h] with ω he ha
  have hω : D ω = tape (J ω) := he.symm
  dsimp only
  rw [hω]
  obtain ⟨ha₁,ha₂,ha₃,ha₄⟩ := wind_identities plan hp (J ω)
  refine ⟨ha₁,ha₂,ha₃,ha₄,?_⟩
  rw [← tape_wind]
  exact ha

end TetrominoDeposition.Cell
