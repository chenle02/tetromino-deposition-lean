/-
Le Chen. A square-integrable version of the ramp on the full film. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripRampTarget
public import TetrominoDeposition.Cell.RampMovement
public import TetrominoDeposition.Cell.ScoreMGF
public import TetrominoDeposition.Cell.FilmSpeed

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set
open scoped NNReal

namespace TetrominoDeposition.Cell.Chord

open Graphical

lemma rampReader_meas (T : Time) (u : ℝ) (b : Bool) (m z q : ℝ) :
    Measurable (rampReader T u b m z q) := by
  have hp : Measurable (fun a : ScoreField => (a 0 (initialWindow T) .output u).1) :=
    measurable_id.eval.eval.eval.eval.fst
  exact (ramp_meas b m z q).comp (hp.comp
    (scores_meas.comp (measurable_fst.prodMk (marks_meas.comp measurable_snd))))

lemma rampReader_eq (T : Time) (u : ℝ) (b : Bool) (m z q : ℝ) (r : Counts × Bits)
    (hg : good r.1) (hd : exactDepth r.1) :
    rampReader T u b m z q r = rampTail b m z q (recordScore T u (r.1,marks r.2)) := by
  rw [rampReader, scores_eq hg hd]
  rfl

/-- The intercept is kept since no restriction on the ramp parameters
is required for this moment. -/
lemma rampReader_two {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]
    (hc : MarkedClocks α ρ frames flags) (T : Time) (u : ℝ) (b : Bool) (m z q : ℝ) :
    MemLp (fun f => rampReader T u b m z q (frames f,flags f)) 2 ρ := by
  let X := scoreFromZero frames (marks ∘ flags) .output u 0 T
  have he : integrableExpSet X ρ = univ :=
    eq_univ_of_forall (score_exp_int (cell_inputs hc) .output u 0 T)
  have hx : MemLp X 2 ρ := by
    simpa using memLp_of_mem_interior_integrableExpSet
      (show (0 : ℝ) ∈ interior (integrableExpSet X ρ) by simp [he]) (2 : ℝ≥0)
  have hm := (rampReader_meas T u b m z q).comp (frames_meas.prodMk flags_meas)
  refine (hx.abs.add (memLp_const |rampTail b m z q 0|)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [film_ready hc] with f hf
  rw [Real.norm_eq_abs, rampReader_eq T u b m z q _ hf.1 hf.2]
  change |rampTail b m z q (X f)| ≤ |X f| + |rampTail b m z q 0|
  have h := ramp_short b m z q (X f) 0
  rw [sub_zero] at h
  have ht := abs_add_le (rampTail b m z q (X f) - rampTail b m z q 0) (rampTail b m z q 0)
  rw [sub_add_cancel] at ht
  exact ht.trans (add_le_add h le_rfl)

end TetrominoDeposition.Cell.Chord
