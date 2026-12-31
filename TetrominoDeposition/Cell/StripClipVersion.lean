/-
Le Chen. A measurable representative of the clipped child. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripClipTarget
public import TetrominoDeposition.Cell.RetainedModel
public import TetrominoDeposition.Cell.SlideBound
public import Mathlib.MeasureTheory.Function.FactorsThrough

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripClip

variable {ρ : Measure Film} {α : unitInterval}

/-- A real observable on films has a reader on all count and flag records. -/
lemma reader (F : Film → ℝ) (hm : Measurable F) :
    ∃ Z : Counts × Bits → ℝ, Measurable Z ∧ ∀ f, Z (frames f, flags f) = F f := by
  have h : Measurable[MeasurableSpace.comap tape inferInstance] F := hm
  obtain ⟨G,hG,e⟩ := h.exists_eq_measurable_comp
  refine ⟨fun r => G (r.1, marks r.2),
    hG.comp (measurable_fst.prodMk (marks_meas.comp measurable_snd)), fun f => ?_⟩
  rw [e, comp_apply, tape_eq]

variable [IsProbabilityMeasure ρ]

lemma version (hc : MarkedClocks α ρ frames flags) (t s h l : Time)
    (hs : h+l ≤ s) (B : ℝ) (Φ : Catalogue → ℝ) (hB : 0 ≤ B)
    (hΦ : MemLp (Φ ∘ tape) 2 ρ) :
    let C := clippedChild ρ tape Φ t s h l B
    ∃ Z : Counts × Bits → ℝ, Measurable Z ∧
      (∀ᵐ f ∂ρ, Z (frames f, flags f) = C (tape f) ∧
        |Z (frames f, flags f)| ≤ 2*B) ∧
      pieceAvg ρ (t+h) l (fun f => Z (frames f, flags f)) =ᵐ[ρ] 0 := by
  obtain ⟨d,rfl⟩ := exists_add_of_le hs
  intro C
  let X := hΦ.toLp _
  have hp : RecordModel ρ ρ id tape Φ X :=
    ⟨MeasurePreserving.id _, Eventually.of_forall fun _ => rfl, hΦ.coeFn_toLp⟩
  let Y := centeredChild hc t h l d B X
  have he : ⇑Y =ᵐ[ρ] C ∘ tape := (hp.center hc t h l d B).value
  obtain ⟨Z,hz,hZ⟩ := reader Y (Lp.stronglyMeasurable Y).measurable
  refine ⟨Z,hz,?_,?_⟩
  · filter_upwards [he] with f hf
    rw [hZ, hf, comp_apply]
    exact ⟨rfl, clip_uniform ρ tape Φ t (h+l+d) h l hB (tape f)⟩
  rw [show (fun f => Z (frames f, flags f)) = ⇑Y from funext hZ]
  have hy := proj_ae hc (t+h) l Y
  rw [show projectPiece hc (t+h) l Y = 0 from centered_zero hc t h l d B X] at hy
  exact hy.symm.trans (Lp.coeFn_zero ℝ 2 ρ)

end StripClip

end TetrominoDeposition.Cell
