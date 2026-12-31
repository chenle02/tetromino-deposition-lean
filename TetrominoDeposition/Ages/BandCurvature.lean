/-
Le Chen. Uniform positive curvature at a fixed cap on the slope band. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.AgeTarget
public import TetrominoDeposition.Ages.Cutoff
public import TetrominoDeposition.Cell.OneCellLaw
public import TetrominoDeposition.Cell.ScoreFieldLaw
public import TetrominoDeposition.Cell.Translations

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

universe v

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- The same measurable score reader works on both realizations. -/
lemma score_field_same (X : Diagram Ω) (Y : Diagram Ω') (hα : X.α = Y.α) :
    IdentDistrib (fun ω => scores (X.N ω) (marks (X.B ω)))
      (fun ω => scores (Y.N ω) (marks (Y.B ω))) X.law Y.law := by
  have hy : MarkedClocks X.α Y.law Y.N Y.B := by rw [hα]; exact Y.clocks
  have he := (input_law X.clocks hy).comp
    (scores_meas.comp (measurable_fst.prodMk (marks_meas.comp measurable_snd)))
  refine IdentDistrib.trans (IdentDistrib.of_ae_eq he.aemeasurable_fst ?_).symm
    (he.trans (IdentDistrib.of_ae_eq he.aemeasurable_snd ?_))
  · exact (search_event X.clocks.1).mono fun _ hw => scores_eq hw.1 hw.2 _
  · exact (search_event Y.clocks.1).mono fun _ hw => scores_eq hw.1 hw.2 _

lemma speed_same (X : Diagram Ω) (Y : Diagram Ω') (hα : X.α = Y.α) : X.speed = Y.speed := by
  have hf := score_field_same X Y hα
  have he (u : ℝ) (t : Time) :
      IdentDistrib (scoreFromZero X.N (marks ∘ X.B) .output u 0 t)
        (scoreFromZero Y.N (marks ∘ Y.B) .output u 0 t) X.law Y.law := by
    have hm : Measurable (fun S : ScoreField => (S 0 (initialWindow t) .output u).1) :=
      measurable_id.eval.eval.eval.eval.fst
    exact hf.comp hm
  have hv : velocity X.law X.N (marks ∘ X.B) = velocity Y.law Y.N (marks ∘ Y.B) := by
    funext u
    unfold velocity lineSpeed
    simp only [fun t => (he u t).integral_eq]
  funext u
  unfold speed drift d
  rw [hv,hα]

/-- Minimize on one realization, then transfer the bound at the same fraction. -/
lemma band_curvature {α : unitInterval} {a γ cap : ℝ} (hi : AgeInput.{v} α a γ)
    (ha : 0 < a) (hc : cap ∈ Ioo (0:ℝ) a) :
    ∃ δ : ℝ, 0 < δ ∧ AtFraction.{v} α fun X => ∀ u : ℝ, |u| ≤ a → δ ≤ X.curvature u cap := by
  by_cases he : ∃ (S : Type v) (_ : MeasurableSpace S) (X : Diagram S), X.α = α
  case neg =>
    refine ⟨1,one_pos,?_⟩
    intro S m X hx
    exact (he ⟨S,m,X,hx⟩).elim
  obtain ⟨S,_,X,hx⟩ := he
  obtain ⟨_,_,_,_,h⟩ := hi.2
  have hv := (h S X hx).2.1
  have hs := speed_continuous hv
  have hκ : Continuous (fun u => X.curvature u cap) := by
    unfold curvature
    fun_prop
  have hn : (Icc (-a) a).Nonempty := ⟨0,neg_nonpos.mpr ha.le,ha.le⟩
  obtain ⟨m,hm,hmin⟩ := isCompact_Icc.exists_isMinOn hn hκ.continuousOn
  refine ⟨X.curvature m cap,curvature_pos hv (abs_le.mpr hm) hc,?_⟩
  intro T _ Y hy u hu
  have hsame : Y.curvature u cap = X.curvature u cap := by
    unfold curvature
    rw [speed_same Y X (hy.trans hx.symm)]
  rw [hsame]
  exact hmin (abs_le.mp hu)

end TetrominoDeposition.Ages.Diagram
