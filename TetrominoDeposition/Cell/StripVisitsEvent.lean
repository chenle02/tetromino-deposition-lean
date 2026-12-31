/-
Le Chen. The third level event and the price of a flag outside it. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripVisitsTarget
public import TetrominoDeposition.Cell.BandIndicator
public import TetrominoDeposition.Cell.FilmSpeed
public import TetrominoDeposition.Cell.StripReplacementRamp

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripVisits

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]

lemma level (hc : MarkedClocks α ρ frames flags) (T : Time) (u : ℝ)
    (b : Bool) (m x : ℝ) :
    NullMeasurableSet {f | x < fromMedian b m ((recordScore T u ∘ tape) f)} ρ :=
  nullMeasurableSet_lt aemeasurable_const
    ((side_measurable b m).comp_aemeasurable (film_score_ae hc T u))

omit [IsProbabilityMeasure ρ] in
lemma flag {I w : Film → ℝ} (he : w =ᵐ[ρ] I) (Y : Film → ℝ) (b : Bool) (m x : ℝ) :
    ρ.real {f | w f = 1 ∧ f ∉ {e | x < fromMedian b m (Y e)}} =
      ρ.real {f | I f = 1 ∧ fromMedian b m (Y f) ≤ x} := by
  apply measureReal_congr
  filter_upwards [he] with f hf
  simp only [hf, not_lt]

lemma original (hc : MarkedClocks α ρ frames flags) (T : Time) (u : ℝ)
    (b : Bool) (m z q : ℝ) (D : Film → ℝ) :
    pairing ρ (rampTail b m z q ∘ recordScore T u ∘ tape) D =
      pairing ρ (StripReplacement.reader T u b m z q) D := by
  apply integral_congr_ae
  filter_upwards [film_ready hc] with f hf
  simp only [comp_apply, StripReplacement.reader, tape_eq,
    rampReader_eq T u b m z q (frames f,flags f) hf.1 hf.2]

end StripVisits

end TetrominoDeposition.Cell
