/-
Le Chen. The best path of one piece at the slope u, for L:mix-bins: its displacement and its
cost are functions of the record of the piece, with the same law at all outputs and all ages.
Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.PathCost.Tilted
import TetrominoDeposition.Cell.ScoreFieldLaw
import TetrominoDeposition.Cell.RestartClosure

@[expose] public section

open MeasureTheory ProbabilityTheory Set

noncomputable section

namespace TetrominoDeposition.Mix.Bins

open Ages Graphical Cell PathMotion
open Ages (Diagram)
open Cell.PhysicalModulus
open PathCost (pieceRecord pieceRecord_meas)

variable {S : Type*} [MeasurableSpace S]

/-- The score at the slope u and the output a over the age h, and the offset of its least start. -/
def tiltPick (X : Diagram S) (h u : ℝ) (a : ℤ) (R : Counts × Marks) : ℝ × ℤ :=
  readScores R a (initialWindow (X.physical h)) .output (u / X.d)

lemma tiltPick_meas (X : Diagram S) (h u : ℝ) (a : ℤ) : Measurable (tiltPick X h u a) :=
  scores_meas.eval.eval.eval.eval

/-- The cost of the path that is picked. -/
def pickCost (X : Diagram S) (h u : ℝ) (p : ℝ × ℤ) : ℝ :=
  h * X.speed 0 - (X.d * p.1 - u * p.2 - X.drift * h)

lemma pickCost_meas (X : Diagram S) (h u : ℝ) : Measurable (pickCost X h u) := by
  have h2 : Measurable fun p : ℝ × ℤ => (p.2 : ℝ) :=
    (measurable_of_countable fun i : ℤ => (i:ℝ)).comp measurable_snd
  exact (((measurable_fst.const_mul _).sub (h2.const_mul u)).sub_const _).const_sub _

variable {X : Diagram S}

lemma tiltPick_piece {ω : S} (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (e h u : ℝ) (a : ℤ) :
    tiltPick X h u a (pieceRecord X e h ω) =
      scores (X.N ω) (marks (X.B ω)) a (X.slab e h) .output (u / X.d) := by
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
  rw [tiltPick, readScores, h1, choose_eq hn hd]

/-- The pick is a path of the piece. -/
lemma tiltPick_runs {ω : S} (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) {e h : ℝ} (he : 0 ≤ e)
    (hh : 0 ≤ h) (u : ℝ) (a : ℤ) : ∃ (cs : List ℤ) (q : ℤ),
      runs X ω e (e+h) cs (a + (tiltPick X h u a (pieceRecord X e h ω)).2) a q ∧
        pathCost X h q = pickCost X h u (tiltPick X h u a (pieceRecord X e h ω)) := by
  rw [tiltPick_piece hn hd]
  obtain ⟨⟨q, hq, hp⟩, -⟩ := least_winner (b := marks (X.B ω)) (z := a) (w := X.slab e h)
    (side := .output) (u := u / X.d) hn hd
  obtain ⟨cs, hcs⟩ := ((passage_coe hn (X.slab e h).property).1 hq).1
  refine ⟨cs, q, ?_, ?_⟩
  · rw [X.slab_start, X.slab_finish he hh] at hcs
    exact hcs
  · have hd0 := X.d_pos.ne'
    have h1 : (scores (X.N ω) (marks (X.B ω)) a (X.slab e h) .output (u / X.d)).1 =
        q + u / X.d * (scores (X.N ω) (marks (X.B ω)) a (X.slab e h) .output (u / X.d)).2 := by
      have h2 := hp
      simp only [pay, EndFixed.start, EndFixed.finish, zero_add, Int.cast_zero, sub_zero] at h2
      exact h2.symm
    unfold pathCost pickCost
    rw [h1]
    field_simp
    ring

/-- The pick is at least as good as each path of the piece at its slope. -/
lemma tiltPick_best {ω : S} (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) {e h : ℝ} (he : 0 ≤ e)
    (hh : 0 ≤ h) (u : ℝ) {a x q : ℤ} {cs : List ℤ} (hq : runs X ω e (e+h) cs x a q) :
    u * ((x:ℝ) - a) - pathCost X h q ≤
      u * (tiltPick X h u a (pieceRecord X e h ω)).2 -
        pickCost X h u (tiltPick X h u a (pieceRecord X e h ω)) := by
  rw [tiltPick_piece hn hd]
  have hs := X.slab_start e h
  have hf := X.slab_finish he hh
  have hw : q ∈ weightsAt (X.N ω) (marks (X.B ω)) (X.slab e h).val.1 (X.slab e h).val.2 x a := by
    refine ⟨cs, ?_⟩
    rw [hs, hf]
    exact hq
  have hb₀ := best_weight hn (X.slab e h).property hw
  obtain ⟨k, hk, -⟩ := optimal_weight hn (X.slab e h).property
    (ne_bot_of_le_ne_bot WithBot.coe_ne_bot hb₀)
  have hkq : (q:ℝ) ≤ k := by
    rw [hk] at hb₀
    exact_mod_cast WithBot.coe_le_coe.1 hb₀
  have hm := (score_is_max (b := marks (X.B ω)) (z := a) (w := X.slab e h) (side := .output)
    (u := u / X.d) hn hd).2 (mem_image_of_mem _ (show ((x - a, k) : ℤ × ℤ) ∈
      choices (X.N ω) (marks (X.B ω)) a (X.slab e h) .output by
      simp only [choices, mem_ofPred_eq, EndFixed.start, EndFixed.finish]
      rwa [add_sub_cancel]))
  change _ ≤ lineScore _ _ _ _ _ _ at hm
  simp only [pay, EndFixed.start, EndFixed.finish, zero_add, Int.cast_zero, sub_zero,
    Int.cast_sub] at hm
  have hd0 := X.d_pos
  have h1 := mul_le_mul_of_nonneg_left hm hd0.le
  have h2 : X.d * (k + u / X.d * ((x:ℝ) - a)) = X.d * k + u * ((x:ℝ) - a) := by field_simp
  rw [h2] at h1
  have h3 := mul_le_mul_of_nonneg_left hkq hd0.le
  unfold pathCost pickCost
  simp only [scores]
  linarith

/-- The pick has the same law at every output and at every age. -/
lemma tiltPick_law (e h u : ℝ) (a : ℤ) :
    IdentDistrib (fun ω => tiltPick X h u a (pieceRecord X e h ω))
      (fun ω => scores (X.N ω) (marks (X.B ω)) 0 (initialWindow (X.physical h)) .output (u / X.d))
      X.law X.law := by
  let F : ScoreField → ℝ × ℤ := fun f => f 0 (initialWindow (X.physical h)) .output (u / X.d)
  have hF : Measurable F := measurable_id.eval.eval.eval.eval
  have ms : Measurable (shift (A := Window → EndFixed → ℝ → ℝ × ℤ) a) :=
    Measurable.of_eval fun z => measurable_pi_apply (z+a)
  have hi := cell_inputs X.clocks
  have h1 := (markedRestart.2 (cellLaw X.α) S X.law X.N (marks ∘ X.B) hi (X.physical e)).2.comp
    ((hF.comp ms).comp measurable_snd)
  have h2 := (score_field_law hi a).comp hF
  have h3 : (fun ω => tiltPick X h u a (pieceRecord X e h ω)) =ᵐ[X.law]
      fun ω => F (shift a (laterScores (X.physical e) (scores (X.N ω) (marks (X.B ω))))) := by
    filter_upwards [search_event X.clocks.1] with ω hω
    rw [tiltPick_piece hω.1 hω.2]
    simp only [F, shift, laterScores, zero_add]
    rfl
  have h4 : AEMeasurable (fun ω => tiltPick X h u a (pieceRecord X e h ω)) X.law :=
    ((tiltPick_meas X h u a).comp (pieceRecord_meas e h)).aemeasurable
  exact (IdentDistrib.of_ae_eq h4 h3).trans (h1.trans h2)

end TetrominoDeposition.Mix.Bins
