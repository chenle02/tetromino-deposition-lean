/-
Le Chen. Resampling and translating clocks on a deterministic interval. Book, Chapter 14.
Fixed positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.FilmTransfer
public import TetrominoDeposition.Cell.ScoreFieldLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {t s u d l T : Time} {x y z k : ℤ} {i j : ℕ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V θ ξ B C L R ν Z A U Y : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g z₀ : Film}

lemma build_model (hc : MarkedClocks α P N M) :
    ∃ (ρ : Measure Film) (_ : IsProbabilityMeasure ρ), MarkedClocks α ρ frames flags ∧
      ∃ f : Ω → Film, MeasurePreserving f P ρ ∧ ∀ᵐ ω ∂P, tape (f ω) = (N ω,marks (M ω)) := by
  obtain ⟨f,hm,hf⟩ := film_lift hc
  have hp : MeasurePreserving f P (P.map f) := ⟨hm,rfl⟩
  have hρ : IsProbabilityMeasure (P.map f) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  exact ⟨P.map f,hρ,film_marked hc (film_law hc hm hf),f,hp,hf⟩

lemma onto_model (hc : MarkedClocks α P N M) (hρ : MarkedClocks α ρ frames flags) :
    ∃ f : Ω → Film, MeasurePreserving f P ρ ∧ ∀ᵐ ω ∂P, tape (f ω) = (N ω,marks (M ω)) := by
  obtain ⟨f,hm,hf⟩ := film_lift hc
  refine ⟨f,⟨hm,tape_inj ?_⟩,hf⟩
  rw [Measure.map_map tape_meas hm,Measure.map_congr (show tape ∘ f =ᵐ[P]
    recordOf N (marks ∘ M) from hf),← record_tape]
  exact ((input_law hc hρ).comp (measurable_fst.prodMk (marks_meas.comp measurable_snd))).map_eq

lemma gain_equiv (hc : MarkedClocks α P N M) (hρ : MarkedClocks α ρ frames flags)
    (t : Time) (w : ℝ) (z : ℤ) :
    IdentDistrib (scoreFromZero N (marks ∘ M) .output w z t)
      (scoreFromZero frames (marks ∘ flags) .output w z t) P ρ := by
  have hr := (input_law hc hρ).comp
    (scores_meas.comp (measurable_fst.prodMk (marks_meas.comp measurable_snd)))
  have h := hr.comp (show Measurable (fun a : ScoreField => (a z (initialWindow t) .output w).1)
    from measurable_id.eval.eval.eval.eval.fst)
  refine IdentDistrib.trans (IdentDistrib.of_ae_eq h.aemeasurable_fst ?_).symm
    (h.trans (IdentDistrib.of_ae_eq h.aemeasurable_snd ?_))
  · exact (search_event (cell_inputs hc).1).mono fun ω hw =>
      congrArg (fun a : ScoreField => (a z (initialWindow t) .output w).1)
        (scores_eq hw.1 hw.2 (marks (M ω)))
  exact (search_event (cell_inputs hρ).1).mono fun ω hw =>
    congrArg (fun a : ScoreField => (a z (initialWindow t) .output w).1)
      (scores_eq hw.1 hw.2 (marks (flags ω)))

end Chord

end TetrominoDeposition.Cell
