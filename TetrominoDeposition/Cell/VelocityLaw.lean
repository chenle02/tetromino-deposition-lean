/-
Le Chen. Proof of `Cell.VelocityLaw`. Route: `input_law`, then `marks`, then
`readScores` a.e. equal to the scores on each side (`scores_eq`, `search_event`),
`integral_eq` for each m at (0, initialWindow (m+1), side, u), then `lineSpeed` as the
supremum.
-/
module

public import TetrominoDeposition.Cell.VelocityLawTarget
public import TetrominoDeposition.Cell.ScoreFieldLaw
public import TetrominoDeposition.Cell.Translations
public import TetrominoDeposition.Cell.OneCellLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Cell

open Graphical

/-- The score read from the record: a measurable function of (counts, bits). -/
def readScore (side : EndFixed) (u : ℝ) (t : Time) (r : Counts × Bits) : ℝ :=
  (readScores (r.1, marks r.2) 0 (initialWindow t) side u).1

lemma readScore_meas (side : EndFixed) (u : ℝ) (t : Time) : Measurable (readScore side u t) :=
  ((measurable_pi_apply u).comp ((measurable_pi_apply side).comp
    ((measurable_pi_apply (initialWindow t)).comp ((measurable_pi_apply (0 : ℤ)).comp
      (scores_meas.comp (measurable_fst.prodMk (marks_meas.comp measurable_snd))))))).fst

/-- On marked clocks the score from zero is a.s. the score read from the record
(`search_event`: good and exact depth a.s.; then `scores_eq`). -/
lemma score_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits} (h : MarkedClocks α P N M)
    (side : EndFixed) (u : ℝ) (t : Time) :
    (fun ω => scoreFromZero N (marks ∘ M) side u 0 t ω) =ᵐ[P]
      fun ω => readScore side u t (N ω, M ω) := by
  filter_upwards [search_event h.1] with ω hω
  simp only [scoreFromZero, readScore, Function.comp_apply, scores_eq hω.1 hω.2]
  rfl

theorem velocityLaw : VelocityLaw.{u, w} := by
  intro α Ω _ P _ N M Ω' _ P' _ N' M' h h' side u
  have hid := input_law h h'
  have key : ∀ m : ℕ, ∫ ω, scoreFromZero N (marks ∘ M) side u 0 ((m + 1 : ℕ) : Time) ω ∂P =
      ∫ ω, scoreFromZero N' (marks ∘ M') side u 0 ((m + 1 : ℕ) : Time) ω ∂P' := fun m => by
    rw [integral_congr_ae (score_ae h side u _), integral_congr_ae (score_ae h' side u _)]
    exact (hid.comp (readScore_meas side u _)).integral_eq
  simp only [lineSpeed, key]

end TetrominoDeposition.Cell
