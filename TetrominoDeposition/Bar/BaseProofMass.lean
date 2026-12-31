/-
Le Chen. The change of the base total of the upright bar over the horizon, and its mass over
the prices. Proofs of `BaseChangeValue` and `BaseMass` (Bar/BaseTarget.lean). EDGE-FIRST ONLY,
as in T:sh-order. Book, Chapter 20. The facts on the free score are proved in
Bar/ScoreProof.lean. On the clocks translated by one site the list one step to the left
against `j` is the list in place against `j + 1`.
-/
module

public import TetrominoDeposition.Bar.BaseProofEnds
public import TetrominoDeposition.Bar.ScoreProof
public import TetrominoDeposition.Exchange.PriceIdentity.EndLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Bar

open Graphical Cell
open Exchange.PriceIdentity (sup_experiment max_sub_split price_total integrable_of_sq
  scoreDepth_sq_integrable)

universe u

theorem baseChangeValue : BaseChangeValue := by
  intro n hn hd hor A hA f j hj bp
  have hs : ∀ k : Fin (Gaussian.FlatSide.experiment A hA f j).size,
      (Gaussian.FlatSide.experiment A hA f j).site k < (Gaussian.FlatSide.experiment A hA f j).j :=
    fun k => hj _ (A.orderIsoOfFin rfl k).2
  have hS := fun i => (barScoreRead.2 n hn hd hor i).2
  have hJ : mJBot n edgeMarks hor (Gaussian.FlatSide.experiment A hA f j) =
      ((barScore n hor j : ℝ) : WithBot ℝ) := hS j
  have h0 : mABot n edgeMarks hor (Gaussian.FlatSide.experiment A hA f j) =
      ((Gaussian.offered A hA f (barScore n hor) : ℝ) : WithBot ℝ) := by
    rw [← sup_experiment hA f _ j]
    exact Finset.sup_congr rfl fun k _ => by rw [hS]
  have h1 : mABotLeft n edgeMarks hor (Gaussian.FlatSide.experiment A hA f j) =
      ((Gaussian.offered A hA f (fun i => barScore n hor (i-1)) : ℝ) : WithBot ℝ) := by
    rw [← sup_experiment hA f _ j]
    exact Finset.sup_congr rfl fun k _ => by rw [hS]
  dsimp only
  unfold baseChange baseVal
  rw [baseAtHor n _ hn hor _ bp hs, baseAtZero n _ hn, hJ, h0, h1, ← WithBot.coe_add,
    ← WithBot.coe_max, ← WithBot.coe_max, WithBot.unbotD_coe, WithBot.unbotD_coe,
    max_sub_split, max_sub_split]
  ring

section Law

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Counts}

lemma clocks_shift (h : Clocks P N) (d : ℤ) : Clocks P fun ω => shift d (N ω) := by
  obtain ⟨hm, hr, hi, hj, hl⟩ := h
  have hf : Measurable (shift d : Counts → Counts) :=
    Measurable.of_eval fun i => measurable_pi_apply (i+d)
  exact ⟨hf.comp hm, hr.mono fun ω hw i => hw (i+d),
    hi.precomp (g := fun i => i+d) (fun _ _ => add_right_cancel), fun i => hj (i+d),
    fun i => hl (i+d)⟩

variable [IsProbabilityMeasure P]

/-- The score is at most four times the search depth, whose square is integrable. -/
lemma barScore_integrable (hN : Clocks P N) (r : Time) (i : ℤ) :
    Integrable (fun ω => barScore (N ω) r i) P := by
  have hm : Measurable fun ω => barScore (N ω) r i := (barScoreRead.1 r i).comp hN.1
  refine integrable_of_sq hm (((scoreDepth_sq_integrable hN i (initialWindow r) .output).const_mul
    ((4:ℝ)^2)).mono' (hm.pow_const 2).aestronglyMeasurable ?_)
  filter_upwards [search_event hN] with ω hw
  rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow, (barScoreRead.2 _ hw.1 hw.2 r i).1]
  refine pow_le_pow_left₀ (lineScore_nonneg hw.1 hw.2) ?_ 2
  simpa using score_bound (b := edgeMarks) (z := i) (w := initialWindow r)
    (side := .output) (u := 0) hw.1 hw.2

theorem baseMass : BaseMass.{u} := by
  intro Ω _ P _ N hN hor A hA f j hj Φ hΦ
  let G : ℤ → Counts → ℝ := fun c n => Gaussian.offered A hA f (barScore n hor) - barScore n hor c
  have hG (c : ℤ) : Measurable (G c) :=
    ((Gaussian.FlatProof.offered_measurable hA f).comp
      (Measurable.of_eval (barScoreRead.1 hor))).sub (barScoreRead.1 hor c)
  have hM := clocks_shift hN (-1)
  let X : Ω → ℝ := fun ω => G j (N ω)
  let Y : Ω → ℝ := fun ω => G (j+1) (shift (-1) (N ω))
  have hX : Measurable X := (hG j).comp hN.1
  have hY : Measurable Y := (hG (j+1)).comp hM.1
  have hX2 : Integrable (fun ω => X ω ^ 2) P := (barSquareInt A hA f hor j).2 Ω P N hN
  have hY2 : Integrable (fun ω => Y ω ^ 2) P := (barSquareInt A hA f hor (j+1)).2 Ω P _ hM
  -- one mean: the scores at `j` and `j + 1` have the same mean
  have hone : ∫ ω, barScore (N ω) hor (j+1) ∂P = ∫ ω, barScore (N ω) hor j ∂P := by
    rw [← barClockLaw Ω P N Ω P N hN hN (-1) _ (barScoreRead.1 hor (j+1))]
    refine integral_congr_ae ?_
    filter_upwards [search_event hN, search_event hM] with ω h1 h2
    rw [barScoreShift _ _ h1.1 h1.2 h2.1 h2.2, add_neg_cancel_right]
  have hm : ∫ ω, X ω ∂P = ∫ ω, Y ω ∂P := by
    have hY' : ∫ ω, Y ω ∂P = ∫ ω, G (j+1) (N ω) ∂P :=
      barClockLaw Ω P N Ω P N hN hN (-1) _ (hG (j+1))
    have he (ω : Ω) : G (j+1) (N ω) =
        X ω + (barScore (N ω) hor j - barScore (N ω) hor (j+1)) := by
      simp only [X, G]; ring
    have hS := barScore_integrable hN hor
    have hd : Integrable (fun ω => barScore (N ω) hor j - barScore (N ω) hor (j+1)) P :=
      (hS j).sub (hS (j+1))
    rw [hY']
    simp only [he]
    rw [integral_add (integrable_of_sq hX hX2) hd, integral_sub (hS j) (hS (j+1)), hone,
      sub_self, add_zero]
  have hchange (bp : ℝ) :
      ∫ ω, baseChange (N ω) hor (Gaussian.FlatSide.experiment A hA f j) bp ∂P =
        ∫ ω, (max (Y ω - bp) 0 - max (X ω - bp) 0) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [search_event hN, search_event hM] with ω h1 h2
    have hsc (i : ℤ) : barScore (shift (-1) (N ω)) hor i = barScore (N ω) hor (i-1) :=
      barScoreShift _ _ h1.1 h1.2 h2.1 h2.2 hor i
    have hv := baseChangeValue (N ω) h1.1 h1.2 hor A hA f j hj bp
    dsimp only at hv
    have hf : barScore (shift (-1) (N ω)) hor = fun i => barScore (N ω) hor (i-1) := funext hsc
    simp only [hv, X, Y, G, hf, add_sub_cancel_right]
  simp only [hchange] at hΦ
  have htot := price_total hX hY hX2 hY2 hm hΦ
  have hYv : ∫ ω, Y ω ^ 2 ∂P = ∫ ω, barSquare A hA f hor (j+1) (N ω) ∂P :=
    barClockLaw Ω P N Ω P N hN hN (-1) _ (barSquareInt.{u} A hA f hor (j+1)).1
  rw [hYv] at htot
  exact htot

end Law

end TetrominoDeposition.Bar
