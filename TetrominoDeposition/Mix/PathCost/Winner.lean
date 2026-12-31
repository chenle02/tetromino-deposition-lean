/-
Le Chen. L:mix-a33, for the lower bound at a tilt: the flat winner of one
piece, read from the record of the piece. Its law does not depend on the piece or on the site,
and by E:mix-10 the exponential moment of its cost and displacement is bounded.
-/
module

public import TetrominoDeposition.Mix.PathCost.Bins
import TetrominoDeposition.Cell.ScoreFieldLaw
import TetrominoDeposition.Cell.RestartClosure
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Mix.PathCost

open Ages Graphical Cell PathMotion
open Ages (Diagram)
open Cell.PhysicalModulus

variable {S : Type*} [MeasurableSpace S]

/-- The flat score at the output a over the age h, and the offset of its least start. -/
def flatPick (X : Diagram S) (h : ℝ) (a : ℤ) (R : Counts × Marks) : ℝ × ℤ :=
  readScores R a (initialWindow (X.physical h)) .output (0 / X.d)

lemma flatPick_meas (X : Diagram S) (h : ℝ) (a : ℤ) : Measurable (flatPick X h a) :=
  scores_meas.eval.eval.eval.eval

/-- The cost and the displacement of a winner, in units of the scale A. -/
def pickSize (X : Diagram S) (h A : ℝ) (p : ℝ × ℤ) : ℝ :=
  |X.d * p.1 - X.drift * h - h * X.speed 0| / A + |(p.2 : ℝ)| / A ^ 2

lemma pickSize_meas (X : Diagram S) (h A : ℝ) : Measurable (pickSize X h A) := by
  have h1 : Measurable fun p : ℝ × ℤ => X.d * p.1 - X.drift * h - h * X.speed 0 :=
    ((measurable_fst.const_mul _).sub_const _).sub_const _
  have h2 : Measurable fun p : ℝ × ℤ => (p.2 : ℝ) :=
    (measurable_of_countable fun i : ℤ => (i:ℝ)).comp measurable_snd
  exact ((continuous_abs.measurable.comp h1).div_const A).add
    ((continuous_abs.measurable.comp h2).div_const _)

variable {X : Diagram S}

/-- The record of a piece gives the scores of the piece. -/
lemma flatPick_piece {ω : S} (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (e h : ℝ) (a : ℤ) :
    flatPick X h a (pieceRecord X e h ω) =
      scores (X.N ω) (marks (X.B ω)) a (X.slab e h) .output (0 / X.d) := by
  have hg : good (pieceRecord X e h ω).1 := good_modSlab hn _ _ _
  have h1 : tested (pieceRecord X e h ω) a (initialWindow (X.physical h)) .output =
      choices (X.N ω) (marks (X.B ω)) a (X.slab e h) .output := by
    refine (tested_eq (b := (pieceRecord X e h ω).2) hg).trans ?_
    ext p
    simp only [choices, mem_ofPred_eq]
    rw [passage_coe hg (initialWindow (X.physical h)).property,
      passage_coe hn (X.slab e h).property]
    have h2 : weightsAt (pieceRecord X e h ω).1 (pieceRecord X e h ω).2
        (initialWindow (X.physical h)).val.1 (initialWindow (X.physical h)).val.2
        (EndFixed.output.start a p.1) (EndFixed.output.finish a p.1) =
        weightsAt (X.N ω) (marks (X.B ω)) (X.slab e h).val.1 (X.slab e h).val.2
        (EndFixed.output.start a p.1) (EndFixed.output.finish a p.1) := by
      ext q
      exact weightsAt_modSlab_iff hn _ _ _ _ _ le_rfl _ _ _
    rw [h2]
  rw [flatPick, readScores, h1, choose_eq hn hd]

/-- The winner is a path of the piece. -/
lemma pick_runs {ω : S} (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) {e h : ℝ} (he : 0 ≤ e)
    (hh : 0 ≤ h) (a : ℤ) : ∃ (cs : List ℤ) (q : ℤ),
      runs X ω e (e+h) cs (a + (flatPick X h a (pieceRecord X e h ω)).2) a q ∧
        (q:ℝ) = (flatPick X h a (pieceRecord X e h ω)).1 := by
  rw [flatPick_piece hn hd]
  obtain ⟨⟨q, hq, hp⟩, -⟩ := least_winner (b := marks (X.B ω)) (z := a) (w := X.slab e h)
    (side := .output) (u := 0 / X.d) hn hd
  obtain ⟨cs, hcs⟩ := ((passage_coe hn (X.slab e h).property).1 hq).1
  refine ⟨cs, q, ?_, ?_⟩
  · rw [X.slab_start, X.slab_finish he hh] at hcs
    exact hcs
  · rw [zero_div] at hp ⊢
    simpa [pay, scores] using hp

/-- The winner of a piece has the same law at every output and at every age. -/
lemma pick_law (e h : ℝ) (a : ℤ) :
    IdentDistrib (fun ω => flatPick X h a (pieceRecord X e h ω))
      (fun ω => scores (X.N ω) (marks (X.B ω)) 0 (initialWindow (X.physical h)) .output (0 / X.d))
      X.law X.law := by
  let F : ScoreField → ℝ × ℤ := fun f => f 0 (initialWindow (X.physical h)) .output (0 / X.d)
  have hF : Measurable F := measurable_id.eval.eval.eval.eval
  have ms : Measurable (shift (A := Window → EndFixed → ℝ → ℝ × ℤ) a) :=
    Measurable.of_eval fun z => measurable_pi_apply (z+a)
  have hi := cell_inputs X.clocks
  have h1 := (markedRestart.2 (cellLaw X.α) S X.law X.N (marks ∘ X.B) hi (X.physical e)).2.comp
    ((hF.comp ms).comp measurable_snd)
  have h2 := (score_field_law hi a).comp hF
  have h3 : (fun ω => flatPick X h a (pieceRecord X e h ω)) =ᵐ[X.law]
      fun ω => F (shift a (laterScores (X.physical e) (scores (X.N ω) (marks (X.B ω))))) := by
    filter_upwards [search_event X.clocks.1] with ω hω
    rw [flatPick_piece hω.1 hω.2]
    simp only [F, shift, laterScores, zero_add]
    rfl
  have h4 : AEMeasurable (fun ω => flatPick X h a (pieceRecord X e h ω)) X.law :=
    ((flatPick_meas X h a).comp (pieceRecord_meas e h)).aemeasurable
  exact (IdentDistrib.of_ae_eq h4 h3).trans (h1.trans h2)

/-- E:mix-10 for the winner at the output 0. -/
lemma pick_tail {h A c C : ℝ} (hA : 0 < A) (H : ∀ z : ℝ, 0 < z →
      X.law.real {ω | z * A < |X.score 0 h 0 0 ω - h * X.speed 0|} ≤ C * Real.exp (-(c * z)) ∧
      X.law.real (startsFar X h (z * A ^ 2)) ≤ C * Real.exp (-(c * z))) {z : ℝ} (hz : 0 < z) :
    X.law.real {ω | z < pickSize X h A (flatPick X h 0 (pieceRecord X 0 h ω))} ≤
      2 * C * Real.exp (-(c/2 * z)) := by
  obtain ⟨h1, h2⟩ := H (z/2) (half_pos hz)
  have h3 : X.law.real {ω | z < pickSize X h A (flatPick X h 0 (pieceRecord X 0 h ω))} ≤
      X.law.real ({ω | z/2 * A < |X.score 0 h 0 0 ω - h * X.speed 0|} ∪
        startsFar X h (z/2 * A ^ 2)) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [search_event X.clocks.1] with ω hω hlt
    change z < pickSize X h A (flatPick X h 0 (pieceRecord X 0 h ω)) at hlt
    rw [flatPick_piece hω.1 hω.2] at hlt
    by_contra hn
    rw [mem_union, not_or] at hn
    have h4 := (div_le_iff₀ hA).2 (not_lt.1 hn.1)
    obtain ⟨⟨q, hq, hp⟩, -⟩ := least_winner (b := marks (X.B ω)) (z := 0) (w := X.slab 0 h)
      (side := .output) (u := 0 / X.d) hω.1 hω.2
    set i := (scores (X.N ω) (marks (X.B ω)) 0 (X.slab 0 h) .output (0 / X.d)).2
    have h5 : |(i:ℝ)| ≤ z/2 * A ^ 2 := by
      refine not_lt.1 fun hlt => hn.2 ⟨i, hlt, q, ?_, ?_⟩
      · simpa [choices, EndFixed.start, EndFixed.finish] using hq
      · have h6 : (q:ℝ) = lineScore (X.N ω) (marks (X.B ω)) 0 (X.slab 0 h) .output (0 / X.d) := by
          rw [← hp]
          simp [pay]
        rw [h6, zero_mul, add_zero]
        rfl
    have h6 := (div_le_iff₀ (show 0 < A ^ 2 by positivity)).2 h5
    have h7 : |X.score 0 h 0 0 ω - h * X.speed 0| / A + |(i:ℝ)| / A ^ 2 ≤ z := by linarith
    exact absurd hlt (not_lt.2 h7)
  refine h3.trans ((measureReal_union_le _ _).trans ?_)
  have h4 : c * (z/2) = c/2 * z := by ring
  rw [h4] at h1 h2
  linarith

/-- The weight of a piece whose winner at the output a starts at b. -/
def pickWeight (X : Diagram S) (h A θ : ℝ) (a b : ℤ) (R : Counts × Marks) : ℝ≥0∞ :=
  if a + (flatPick X h a R).2 = b then
    ENNReal.ofReal (Real.exp (θ * pickSize X h A (flatPick X h a R))) else 0

lemma pickWeight_meas (h A θ : ℝ) (a b : ℤ) : Measurable (pickWeight X h A θ a b) := by
  have h1 := flatPick_meas X h a
  refine Measurable.ite ?_
    ((((pickSize_meas X h A).comp h1).const_mul θ).exp.ennreal_ofReal) measurable_const
  exact (measurable_of_countable fun i : ℤ => a + i).comp h1.snd (measurableSet_singleton b)

lemma pickWeight_sum (h A θ : ℝ) (a : ℤ) (R : Counts × Marks) : ∑' b, pickWeight X h A θ a b R =
    ENNReal.ofReal (Real.exp (θ * pickSize X h A (flatPick X h a R))) := by
  simp only [pickWeight]
  rw [tsum_eq_single (a + (flatPick X h a R).2) fun b hb => ite_eq_right fun h => hb h.symm]
  exact ite_eq_left rfl

lemma pickWeight_law (e h A θ : ℝ) (a b : ℤ) :
    ∫⁻ ω, pickWeight X h A θ a b (pieceRecord X e h ω) ∂X.law =
      ∫⁻ ω, pickWeight X h A θ a b (pieceRecord X 0 h ω) ∂X.law := by
  let W : ℝ × ℤ → ℝ≥0∞ := fun p =>
    if a + p.2 = b then ENNReal.ofReal (Real.exp (θ * pickSize X h A p)) else 0
  have hW : Measurable W := by
    refine Measurable.ite ?_ (((pickSize_meas X h A).const_mul θ).exp.ennreal_ofReal)
      measurable_const
    exact (measurable_of_countable fun i : ℤ => a + i).comp measurable_snd
      (measurableSet_singleton b)
  exact (((pick_law e h a).trans (pick_law 0 h a).symm).comp hW).lintegral_eq

/-- The row sums of the means are at most one exponential moment. -/
lemma pickWeight_row {h A c C : ℝ} (hA : 0 < A) (hc : 0 < c) (hC : 0 < C)
    (H : ∀ z : ℝ, 0 < z →
      X.law.real {ω | z * A < |X.score 0 h 0 0 ω - h * X.speed 0|} ≤ C * Real.exp (-(c * z)) ∧
      X.law.real (startsFar X h (z * A ^ 2)) ≤ C * Real.exp (-(c * z))) (a : ℤ) :
    ∑' b, ∫⁻ ω, pickWeight X h A (c/4) a b (pieceRecord X 0 h ω) ∂X.law ≤
      ENNReal.ofReal (expMomentBound (2*C) (c/2) (c/4)) := by
  have hm (b : ℤ) :
      AEMeasurable (fun ω => pickWeight X h A (c/4) a b (pieceRecord X 0 h ω)) X.law :=
    ((pickWeight_meas h A _ a b).comp (pieceRecord_meas 0 h)).aemeasurable
  rw [← lintegral_tsum hm]
  simp only [pickWeight_sum]
  have hs := pickSize_meas X h A
  have h1 := ((pick_law (X := X) 0 h a).trans (pick_law 0 h 0).symm).comp
    ((hs.const_mul (c/4)).exp.ennreal_ofReal)
  refine h1.lintegral_eq.trans_le ?_
  exact tail_exp_moment (hs.comp ((flatPick_meas X h 0).comp (pieceRecord_meas 0 h)))
    (by linarith) (half_pos hc) (by linarith) (by linarith)
    fun z hz => pick_tail hA H (by linarith)

end TetrominoDeposition.Mix.PathCost
