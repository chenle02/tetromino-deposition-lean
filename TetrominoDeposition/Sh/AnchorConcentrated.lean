/-
Le Chen. T:sh-order. The concentration of the anchor scores, E:sh-equilibrium-3.
The speed claims are in Sh/AnchorShape.lean. Book, Chapter 20. The named inputs are Q0,
`Sh.AnchorLayer`, and K2b of the common chord, `Sh.Speed.Comparison`.
-/
module

public import TetrominoDeposition.Sh.AnchorShape
public import TetrominoDeposition.Sh.Speed.Target

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal

namespace TetrominoDeposition.Sh

open Graphical Cell

universe u

lemma square_clock : chordClock (Measure.dirac ((10, false) : Mark)) = 1 := by
  have e : chordClock (Measure.dirac ((10, false) : Mark)) =
      Landing.width (10, false) *
        (((Landing.width (10, false) : ℝ) - 1) / 2 + chordEdge (10, false)) := by
    unfold chordClock
    rw [Finset.sum_eq_single ((10, false) : Mark)]
    · simp
    · intro b _ hb
      simp [measureReal_def, hb.symm]
    · simp
  rw [e, show Landing.width ((10, false) : Mark) = 2 by decide +kernel]
  norm_num [chordEdge]

/-- K2b for the square at the slopes 2u. -/
lemma square_comparison (hK : Speed.Comparison.{u}) {U : ℝ} (hU : 0 ≤ U) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (N : Ω → Counts), Clocks P N → ∀ (t : Time) (u : ℝ), |u| ≤ U →
      ∀ i : ℤ, let M := ∫ ω, column N t u i ω ∂P
        2 * (t * anchorSpeed P N u) - M ≤ C * biasScale t ∧
        ∀ x : ℝ, 0 ≤ x → P.real {ω | x ≤ |column N t u i ω - M|} ≤
          C * Real.exp (-(c * min (x ^ 2 / (1 + (t:ℝ))) x)) := by
  obtain ⟨C, c, hC, hc, k⟩ := hK (Measure.dirac ((10, false) : Mark))
    (by rw [square_clock]; exact one_pos) (2*U) (by positivity)
  refine ⟨C, c, hC, hc, fun Ω _ P _ N hN t u hu i => ?_⟩
  have h := k Ω P N _ (square_inputs hN) t t.coe_nonneg (2*u)
    (by rw [abs_mul, abs_of_pos two_pos]; gcongr) i
  have e : chordScore (Measure.dirac ((10, false) : Mark)) N (fun _ _ => (10, false)) t (2*u) i =
      column N t u i := by
    funext ω
    simp only [chordScore, chordTime, square_clock, div_one, Real.toNNReal_coe]
    rfl
  have g : chordSpeed (Measure.dirac ((10, false) : Mark)) P N (fun _ _ => (10, false)) (2*u) =
      2 * anchorSpeed P N u := by
    simp only [chordSpeed, square_clock, div_one, anchorSpeed]; ring
  simp only [e, g] at h
  refine ⟨le_trans (le_of_eq (by ring)) h.2.2.1, h.2.2.2⟩

lemma biasScale_mono {a t : Time} (h : a ≤ t) : biasScale a ≤ biasScale t := by
  have h' : (a:ℝ) ≤ t := h
  have := a.coe_nonneg
  unfold biasScale
  refine Real.sqrt_le_sqrt (mul_le_mul (by linarith)
    (Real.log_le_log (by linarith) (by linarith)) (Real.log_nonneg (by linarith)) (by linarith))

lemma half_le_biasScale (t : Time) : 1 / 2 ≤ biasScale t := by
  refine Real.le_sqrt_of_sq_le ?_
  have h : Real.log 2 ≤ Real.log (2 + (t:ℝ)) := Real.log_le_log two_pos (by simp)
  nlinarith [Real.log_two_gt_d9, t.coe_nonneg]

lemma log_le_biasScale (t : Time) : Real.log (2 + (t:ℝ)) ≤ biasScale t := by
  refine Real.le_sqrt_of_sq_le ?_
  have h := Real.log_le_sub_one_of_pos (show 0 < 2 + (t:ℝ) by positivity)
  have h0 : 0 ≤ Real.log (2 + (t:ℝ)) := Real.log_nonneg (by linarith [t.coe_nonneg])
  nlinarith

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {t : Time} {u G C : ℝ}

/-- The mean score is within the usual error of the speed, given the same for the columns. -/
lemma mean_deficit (hA : AnchorLayer.{u}) (hN : Clocks P N) (hC : 0 < C)
    (h0 : 0 ≤ anchorSpeed P N u) (hG : anchorSpeed P N u ≤ G)
    (hM : ∀ a : Time, 2 * (a * anchorSpeed P N u) - ∫ ω, column N a u 0 ω ∂P ≤ C * biasScale a) :
    t * anchorSpeed P N u - anchorMean P N t u ≤ (3 * G + C / 2) * biasScale t := by
  set g := anchorSpeed P N u
  have hb := half_le_biasScale t
  have hl := log_le_biasScale t
  let r := (Real.log (2 + (t:ℝ))).toNNReal
  have hr : (r:ℝ) = Real.log (2 + (t:ℝ)) :=
    Real.coe_toNNReal _ (Real.log_nonneg (by linarith [t.coe_nonneg]))
  have hm : 0 ≤ anchorMean P N t u := integral_nonneg_of_ae (by
    filter_upwards [search_event hN] with ω h using score_nonneg h.1 h.2 t u 0)
  have hG0 := h0.trans hG
  have b1 : r * g ≤ G * biasScale t := by
    rw [hr, mul_comm]; exact mul_le_mul hG hl (hr ▸ r.coe_nonneg) hG0
  have b0 : 0 ≤ biasScale t := by linarith
  rcases le_total t r with h | h
  · have q : t * g ≤ r * g := mul_le_mul_of_nonneg_right h h0
    nlinarith [mul_nonneg hG0 b0, mul_nonneg hC.le b0]
  · have ha : ((t - r : Time) : ℝ) = t - r := NNReal.coe_sub h
    have k := envelope_mean hA hN (tsub_le_self : t - r ≤ t) u 0
    rw [ha, sub_sub_cancel, hr, Real.exp_neg, Real.exp_log (by positivity)] at k
    have hup := column_mean_le hN (t - r) u 0
    have hlo := (hM (t - r)).trans
      (mul_le_mul_of_nonneg_left (biasScale_mono (tsub_le_self : t - r ≤ t)) hC.le)
    rw [ha] at hup hlo
    set M := ∫ ω, column N (t - r) u 0 ω ∂P
    have loss : (2 + (t:ℝ))⁻¹ * (M / 2) ≤ G := by
      rw [inv_mul_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg r.coe_nonneg h0, mul_le_mul_of_nonneg_left hG t.coe_nonneg]
    have k' : (1 - (2 + (t:ℝ))⁻¹) * (M / 2) ≤ anchorMean P N t u := k
    nlinarith [mul_le_mul_of_nonneg_left hb hG0]

/-- The event of a large deviation of an anchor, inside three events of the column and clock. -/
lemma score_event (hN : Clocks P N) {x U : ℝ} {a : Time} (hat : a ≤ t) (hu : |u| ≤ U)
    (hx : 2 * U ≤ x) (i : ℤ)
    (hr : ((t:ℝ) - a) * anchorSpeed P N u ≤ x / 4)
    (hM : 2 * (a * anchorSpeed P N u) - ∫ ω, column N a u i ω ∂P ≤ x / 2) :
    P.real {ω | x < |anchorScore N t u i ω - t * anchorSpeed P N u|} ≤
      P.real {ω | x ≤ |column N t u i ω - ∫ ω, column N t u i ω ∂P|} +
      (P.real {ω | x ≤ |column N a u i ω - ∫ ω, column N a u i ω ∂P|} +
        P.real {ω | N ω i t - N ω i a = 0}) := by
  refine le_trans (real_event_le ?_) ((measureReal_union_le _ _).trans
    (add_le_add_right (measureReal_union_le _ _) _))
  filter_upwards [search_event hN] with ω hg h
  have hx0 : 0 ≤ x := (mul_nonneg zero_le_two ((abs_nonneg u).trans hu)).trans hx
  rcases lt_abs.mp h with h | h
  · refine .inl (show x ≤ |_| from le_abs.mpr (.inl ?_))
    have k : anchorScore N t u i ω ≤ column N t u i ω / 2 + |u| := score_le_column hg.1 t u i
    linarith [column_mean_le hN t u i]
  · by_cases hc : N ω i t - N ω i a = 0
    · exact .inr (.inr hc)
    refine .inr (.inl (show x ≤ |_| from le_abs.mpr (.inr ?_)))
    have k : 1 + column N a u i ω / 2 ≤ anchorScore N t u i ω :=
      column_le_score hg.1 hat (by omega) u
    linarith

/-- E:sh-equilibrium-3, from Q0 and the comparison for the columns. -/
theorem anchorConcentration (hA : AnchorLayer.{u}) (hK : Speed.Comparison.{u}) :
    AnchorConcentration.{u} := by
  intro U hU
  obtain ⟨g, hg, -, -, -, hb⟩ := hA.2.2.2.2.2.2.2 1 ⟨zero_lt_one, le_rfl⟩
  obtain ⟨C, c, hC, hc, k⟩ := square_comparison hK hU
  let G := 3 * Real.exp 1 * (1 + U)
  have hG : 0 < G := by positivity
  let D := 3 * G + 2 * C + 4 * U + 1
  let d := min c (1 / (4 * G))
  refine ⟨D, d, by positivity, lt_min hc (by positivity), ?_⟩
  intro Ω _ P _ N hN u hu t s r
  have es : s = g u := speed_eq hA hN hg u
  have h0 : 0 ≤ s := by rw [es]; exact (zero_le_one.trans (le_max_left _ _)).trans (hb u).1
  have hs : s ≤ G := by
    rw [es]; exact (hb u).2.trans (by unfold G; gcongr)
  have er : r = biasScale t := rfl
  have hbt := half_le_biasScale t
  have b0 : 0 ≤ biasScale t := by linarith
  refine ⟨sub_nonneg.mpr (es ▸ mean_le hA hN hg t u), ?_, fun i x hx => ?_⟩
  · refine (mean_deficit hA hN hC h0 hs fun a => (k Ω P N hN a u hu 0).1).trans ?_
    rw [er]
    exact mul_le_mul_of_nonneg_right (by unfold D; linarith) b0
  rw [er] at hx
  have x1 : 2 * U ≤ x := by
    refine le_trans ?_ hx
    unfold D
    nlinarith [mul_nonneg hG.le b0, mul_nonneg hC.le b0, mul_nonneg hU (sub_nonneg.mpr hbt)]
  have x2 : 2 * (C * biasScale t) ≤ x := by
    refine le_trans ?_ hx
    unfold D
    nlinarith [mul_nonneg hG.le b0, mul_nonneg hU b0]
  have hx0 : 0 ≤ x := le_trans (by positivity) x2
  let m := min (x ^ 2 / (1 + (t:ℝ))) x
  have m0 : 0 ≤ m := le_min (by positivity) hx0
  have tail (a : Time) (hat : a ≤ t) :
      P.real {ω | x ≤ |column N a u i ω - ∫ ω, column N a u i ω ∂P|} ≤
        C * Real.exp (-(d * m)) := by
    refine ((k Ω P N hN a u hu i).2 x hx0).trans ?_
    have hat' : (a:ℝ) ≤ t := hat
    have q : m ≤ min (x ^ 2 / (1 + (a:ℝ))) x :=
      min_le_min_right _ (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
    gcongr
    exact min_le_left _ _
  have key (a : Time) (hat : a ≤ t) (hr : ((t:ℝ) - a) * s ≤ x / 4) :=
    score_event (P := P) hN hat hu x1 i hr
      (((k Ω P N hN a u hu i).1.trans (mul_le_mul_of_nonneg_left (biasScale_mono hat) hC.le)).trans
        (by linarith))
  rcases le_or_gt (t * s) x with ht | ht
  · have e : P.real {ω | x < |anchorScore N t u i ω - t * s|} ≤
        P.real {ω | x ≤ |column N t u i ω - ∫ ω, column N t u i ω ∂P|} := by
      apply real_event_le
      filter_upwards [search_event hN] with ω hg h
      have p : 0 ≤ anchorScore N t u i ω := score_nonneg hg.1 hg.2 t u i
      have q : anchorScore N t u i ω ≤ column N t u i ω / 2 + |u| := score_le_column hg.1 t u i
      rcases lt_abs.mp h with h | h
      · refine le_abs.mpr (.inl ?_)
        have := column_mean_le hN t u i
        change _ ≤ 2 * (t * s) at this
        linarith
      · linarith
    refine (e.trans (tail t le_rfl)).trans ?_
    gcongr
    unfold D; linarith
  · let q := (x / (4 * G)).toNNReal
    have hq : (q:ℝ) = x / (4 * G) := Real.coe_toNNReal _ (by positivity)
    have hqs : q * s ≤ x / 4 := by
      rw [hq, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_left hs hx0]
    have hqt : q ≤ t := by
      rw [← NNReal.coe_le_coe, hq, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hs t.coe_nonneg, mul_nonneg t.coe_nonneg hG.le]
    have ha : (t:ℝ) - (t - q : Time) = q := by rw [NNReal.coe_sub hqt]; ring
    refine (key (t - q) tsub_le_self (by rw [ha]; exact hqs)).trans ?_
    have last : P.real {ω | N ω i t - N ω i (t - q) = 0} ≤ Real.exp (-(d * m)) := by
      rw [no_ring hN tsub_le_self, ha, hq, Real.exp_le_exp, neg_le_neg_iff]
      calc d * m ≤ 1 / (4 * G) * x :=
            mul_le_mul (min_le_right _ _) (min_le_right _ _) m0 (by positivity)
        _ = x / (4 * G) := by ring
    have t1 := tail t le_rfl
    have t2 := tail (t - q) tsub_le_self
    have pe := (Real.exp_pos (-(d * m))).le
    refine (add_le_add t1 (add_le_add t2 last)).trans ?_
    unfold D
    nlinarith [mul_nonneg hG.le pe, mul_nonneg hU pe]

end TetrominoDeposition.Sh
