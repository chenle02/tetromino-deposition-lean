/-
T:sh-order, unit 3. Free scores for the edge-first upright bar. The score and each offer are
measured in cells. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Bar.ScoreTarget
import TetrominoDeposition.Exchange.PriceIdentity.SqRhs

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Bar

open Graphical Cell

universe u v

/-- At zero slope the offset contributes nothing to the payoff. The
maximizing offset supplies an actual start, and every start with a
finite passage gives a candidate offset. Missing passages stay at ⊥. -/
private lemma greatest_passage {n : Counts} (hn : good n) (hd : exactDepth n)
    (m : Marks) (r : Time) (i : ℤ) :
    IsGreatest (Set.range fun x => pval n m 0 r x i)
      (↑(lineScore n m i (initialWindow r) .output 0) : WithBot ℝ) := by
  have hs := score_is_max (b := m) (z := i) (w := initialWindow r)
    (side := .output) (u := 0) hn hd
  constructor
  · obtain ⟨⟨o,q⟩,hp,he⟩ := hs.1
    change passage n m 0 r (i+o) i = ↑q at hp
    have hq : (q : ℝ) = lineScore n m i (initialWindow r) .output 0 := by
      simpa only [pay, zero_mul, add_zero] using he
    refine ⟨i+o, ?_⟩
    change pval n m 0 r (i+o) i = _
    rw [pval, hp, ← hq]
    rfl
  · rintro _ ⟨x,rfl⟩
    change pval n m 0 r x i ≤ _
    unfold pval
    cases hp : passage n m 0 r x i with
    | bot => exact bot_le
    | coe q =>
      have hc : (x-i,q) ∈ choices n m i (initialWindow r) .output := by
        change passage n m 0 r (i + (x-i)) i = ↑q
        rwa [add_sub_cancel]
      apply WithBot.coe_le_coe.mpr
      simpa only [pay, zero_mul, add_zero] using hs.2 (Set.mem_image_of_mem _ hc)

lemma barScore_meas (r : Time) (i : ℤ) : Measurable fun n => barScore n r i := by
  have ev : Measurable (fun F : ScoreField => (F i (initialWindow r) .output 0).1) :=
    measurable_id.eval.eval.eval.eval.fst
  have pair : Measurable (fun n : Counts => (n, edgeMarks)) :=
    measurable_id.prodMk measurable_const
  exact ev.comp (scores_meas.comp pair)

lemma barScore_eq_lineScore {n : Counts} (hn : good n) (hd : exactDepth n)
    (r : Time) (i : ℤ) :
    barScore n r i = lineScore n edgeMarks i (initialWindow r) .output 0 :=
  congrArg (fun F : ScoreField => (F i (initialWindow r) .output 0).1)
    (scores_eq hn hd edgeMarks)

theorem barScoreRead : BarScoreRead := by
  refine ⟨barScore_meas, fun n hn hd r i => ⟨barScore_eq_lineScore hn hd r i, ?_⟩⟩
  rw [barScore_eq_lineScore hn hd]
  exact (greatest_passage hn hd edgeMarks r i).csSup_eq

/-- The translated reader sees exactly the same constant marks. -/
theorem barScoreShift : BarScoreShift := by
  intro n d hn hd _ _ r i
  have hs : readScores (shift d n, edgeMarks) = shift d (scores n edgeMarks) :=
    scores_shift hn hd edgeMarks d
  unfold barScore
  rw [hs, scores_eq hn hd]
  rfl

/-- Match whole count paths at sites i+d and i, then use independence
of sites to compare the two fields on unrelated spaces. -/
theorem barClockLaw : BarClockLaw.{u,v} := by
  intro Ω _ P _ N Ω' _ Q _ N' hN hN' d F hF
  have h : IdentDistrib (fun ω => shift d (N ω)) N' P Q :=
    independent_family
      (hN.2.2.1.precomp (g := fun i => i+d) (fun _ _ => add_right_cancel))
      hN'.2.2.1 (fun _ => hN.1.eval) (fun _ => hN'.1.eval)
      (fun i => site_law hN hN' (i+d) i)
  exact (h.comp hF).integral_eq

open Exchange.PriceIdentity

/-- The clock search controls the measurable score directly. Its depth
bound works for all marks, including the constant bar, at any duration. -/
private lemma barScore_sq_integrable {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts}
    (hN : Clocks P N) (r : Time) (i : ℤ) :
    Integrable (fun ω => barScore (N ω) r i ^ 2) P := by
  have hm := (barScore_meas r i).comp hN.1
  have hD := scoreDepth_sq_integrable hN i (initialWindow r) .output
  refine (hD.const_mul ((4 : ℝ)^2)).mono' (hm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [search_event hN] with ω hω
  rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow, barScore_eq_lineScore hω.1 hω.2]
  refine pow_le_pow_left₀ (lineScore_nonneg hω.1 hω.2) ?_ 2
  simpa using score_bound (b := edgeMarks) (z := i) (w := initialWindow r)
    (side := .output) (u := 0) hω.1 hω.2

theorem barSquareInt : BarSquareInt.{u} := by
  intro A hA f r c
  have prof : Measurable (fun n : Counts => barScore n r) :=
    Measurable.of_eval (barScore_meas r)
  constructor
  · have ho := (Gaussian.FlatProof.offered_measurable hA f).comp prof
    exact (ho.sub (barScore_meas r c)).pow_const 2
  · intro Ω _ P _ N hN
    have hm (i : ℤ) : Measurable (fun ω => barScore (N ω) r i) :=
      (barScore_meas r i).comp hN.1
    refine offered_diff_sq_integrable (prof := fun ω => barScore (N ω) r)
      (c := c) (f := f) hA (fun i => (hm i).aemeasurable) ?_
    intro i
    exact sq_int_sub_add (barScore_sq_integrable hN r i) (barScore_sq_integrable hN r c)
      (hm i).aestronglyMeasurable (hm c).aestronglyMeasurable

end TetrominoDeposition.Bar
