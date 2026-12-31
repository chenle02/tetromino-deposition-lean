/-
Le Chen. S6 insertion. Restore the conditioned record and retain independent exterior data.
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.DrawBox

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)

variable {I : Type} {μ : Measure AxisZ} {read : Reader} {k : Request → Rule}
  {r : I → Request} {o : I → Origin} {J : Finset I}

variable [Fintype I] [IsProbabilityMeasure μ]

lemma Plan.output_map (p : Plan μ read k r) (hs : Separated μ read r o J) :
    (μ.prod (uniforms I)).map (changed read k r o J) =
      ProbabilityTheory.cond μ (jointEvent read r o J) := by
  have hp := project_law μ J
  have hm := p.revised_meas o J
  have he : restore o J ∘ contents read r o J = id := funext (restore_input read r o J)
  rw [Measure.map_congr (p.restore_changed o J),
    ← Measure.map_map (restore_meas o J) (hm.comp hp.measurable),
    ← Measure.map_map hm hp.measurable,hp.map_eq,(p.revised_law hs).2,
    Measure.map_map (restore_meas o J) hs.measurable,he,Measure.map_id]

lemma exterior_density {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    [IsProbabilityMeasure ν] (E : Set AxisZ) (g : AxisZ × Y → ℝ≥0∞) :
    (∫⁻ w, g w ∂(ProbabilityTheory.cond μ E).prod ν) ≤
      (μ E)⁻¹ * ∫⁻ w, g w ∂μ.prod ν := by
  rw [ProbabilityTheory.cond,Measure.prod_smul_left,Measure.restrict_prod_eq_prod_univ,
    lintegral_smul_measure]
  exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _

lemma Plan.output.{u} (p : Plan μ read k r) (hs : Separated μ read r o J) :
    OutputLaw.{u} μ read k r o J := by
  have hm := p.out_meas o J
  have hl := p.output_map hs
  have he := (p.revised_law hs).1
  have hp : 0 < ∏ i ∈ J, mass μ read (r i) :=
    pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => (p.adm i).2.2.2.ne')
  refine ⟨p.joint_meas o J,hp,he,hl,?_⟩
  intro Y _ ν _
  have : IsProbabilityMeasure (uniforms I) := by unfold uniforms; infer_instance
  have h : MeasurePreserving (changed read k r o J) (μ.prod (uniforms I))
      (ProbabilityTheory.cond μ (jointEvent read r o J)) := ⟨hm,hl⟩
  have ht := h.prod (MeasurePreserving.id ν)
  refine ⟨ht.map_eq,fun g hg => ?_⟩
  rw [← lintegral_map hg ht.measurable,ht.map_eq,← he]
  exact exterior_density ν _ g

end TetrominoDeposition.Shells.Insertion
