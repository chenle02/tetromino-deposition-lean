/-
Le Chen. Straight fields on deterministic windows, Chapter 20. Use E:sh-equilibrium-3
up to scale R.
-/
module

public import TetrominoDeposition.Sh.Tests.LocalWord
import TetrominoDeposition.Cell.PowerSegmentNumbers

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.AnchorTest

open Graphical
open Cell (Window initialWindow moveWindow)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

open Cell Cell.SpatialTest

lemma marked (hn : Clocks P N) : MarkedClocks 1 P N (fun _ => full) :=
  all_true (physicalInputs Ω P N hn (10,false) (.inl rfl))

lemma window_score (hl : AnchorLaws.{u}) (hn : Clocks P N) {s t : Time} (hst : s ≤ t)
    (i : ℤ) (a : ℝ) :
    IdentDistrib (fun ω => straight (N ω) s t a i) (anchorScore N (t-s) a i) P P := by
  let f := fun x : AnchorField => (x i (initialWindow (t-s))).2 .output a
  have mf : Measurable f := by fun_prop
  have he := ((hl 1 ⟨zero_lt_one,le_rfl⟩ Ω P N hn).2.1 s).comp mf
  refine (IdentDistrib.of_ae_eq he.aemeasurable_fst ?_).symm.trans he
  filter_upwards [(depth_and_good hn).2] with ω hω
  rw [straight_eq hω hst]
  change Sh.score 1 (N ω) full i (moveWindow s (initialWindow (t-s))) .output a = _
  simp only [moveWindow,initialWindow,add_zero,add_tsub_cancel_of_le hst]

/-- One set of constants for all deterministic subwindows of duration at most R. -/
def Bounds (V : ℝ → ℝ) (K c : ℝ) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ (R b : ℝ), 1 ≤ R → 0 < b → b ≤ 1 →
    ∀ (s t : Time), s ≤ t → ((t-s : Time) : ℝ) ≤ R → ∀ a : ℝ, |a| ≤ 1/2 →
      ∀ (i : ℤ) (k : ℕ), 73 * R ≤ k →
        P.real {ω | chain (N ω) s k i (Ioc s t) ∨
          b*R < |straight (N ω) s t a i - ((t-s : Time) : ℝ) * V a|} ≤
            K * (1+R) * Real.exp (-(c * b^2 * R))

lemma bounds (h : TestInputs.{u}) {V : ℝ → ℝ}
    (hv : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → anchorSpeed P N = V) :
    ∃ K c : ℝ, 1 ≤ K ∧ 0 < c ∧ c ≤ 1 ∧ Bounds.{u} V K c := by
  obtain ⟨C,d,hC,hd,H⟩ := h.growth.2.2 (1/2) (by norm_num)
  let c := min 1 (min (d/8) ((1/2)/C^2))
  have hc : 0 < c := by unfold c; positivity
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcd : c ≤ d/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hcc : c * C^2 ≤ 1/2 := (le_div_iff₀ (by positivity)).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨C+2,c,by linarith,hc,hc1,?_⟩
  intro Ω _ P _ N hn R b hR hb hb1 s t hst ht a ha i k hk
  let l : ℝ := ((t-s : Time) : ℝ)
  have hl : 0 ≤ l := NNReal.coe_nonneg _
  have hlR : l ≤ R := ht
  have hr : 0 < R := by linarith
  have hbR : 0 < b*R := by positivity
  let E := Real.exp (-(c*b^2*R))
  have hE : 0 < E := Real.exp_pos _
  by_cases big : C * Real.sqrt ((1+l) * Real.log (2+l)) ≤ b*R
  · have hdep : P.real {ω | chain (N ω) s k i (Ioc s t)} ≤ E := by
      have ht' : (t:ℝ) - s ≤ R := by rwa [NNReal.coe_sub hst] at ht
      refine (depth_tail (marked hn) hst i ht' hr hk).trans (Real.exp_le_exp.mpr ?_)
      exact neg_le_neg (mul_le_of_le_one_left hr.le
        ((mul_le_of_le_one_left (sq_nonneg b) hc1).trans (pow_le_one₀ hb.le hb1)))
    have htail : P.real {ω | b*R < |straight (N ω) s t a i - l * V a|} ≤ C*E := by
      let D := {x : ℝ | b*R < |x - l * V a|}
      have mD : MeasurableSet D := measurableSet_lt measurable_const
        ((continuous_id.sub continuous_const).abs.measurable)
      have e := (window_score h.layer.2.2.2.2.1 hn hst i a).measure_mem_eq mD
      have tail := (H Ω P N hn a ha (t-s)).2.2 i (b*R) big
      rw [hv Ω P N hn] at tail
      refine (congrArg ENNReal.toReal e).le.trans (tail.trans ?_)
      apply mul_le_mul_of_nonneg_left _ hC.le
      apply Real.exp_le_exp.mpr
      refine neg_le_neg ?_
      have hmin : b^2 * R / 8 ≤ min ((b*R)^2 / (1 + l)) (b*R) := by
        refine (Traced.tail_min hb hb1 hR).trans (min_le_min ?_ (half_le_self hbR.le))
        have hh := half_le_self hbR.le
        gcongr
      exact (show c*b^2*R ≤ d*(b^2*R/8) by
        linarith only [mul_le_mul_of_nonneg_right hcd (show 0 ≤ b^2*R by positivity)]).trans
          (mul_le_mul_of_nonneg_left hmin hd.le)
    refine (measureReal_union_le _ _).trans ((add_le_add hdep htail).trans ?_)
    change E + C * E ≤ (C+2)*(1+R)*E
    rw [← one_add_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hE.le
  · refine measureReal_le_one.trans ?_
    have hlog := Real.log_nonneg (show 1 ≤ 2 + l by linarith)
    have hsq := pow_le_pow_left₀ hbR.le (not_le.mp big).le 2
    rw [mul_pow C,Real.sq_sqrt (by positivity)] at hsq
    have hx : b^2*R ≤ C^2*(2*Real.log (2+R)) := by
      apply le_of_mul_le_mul_right _ hr
      calc
        _ = (b*R)^2 := by ring
        _ ≤ _ := hsq
        _ ≤ C^2*(2*R*Real.log (2+R)) := by
          have hl' : 1+l ≤ 2*R := by linarith
          gcongr
        _ = _ := by ring
    have hx'' : c*b^2*R ≤ Real.log (2+R) := by
      rw [mul_assoc]
      refine (mul_le_mul_of_nonneg_left hx hc.le).trans ?_
      rw [← mul_assoc]
      linarith only [mul_le_mul_of_nonneg_right hcc (Real.log_nonneg (show 1 ≤ 2+R by linarith))]
    rw [Real.exp_neg,← div_eq_mul_inv,one_le_div (Real.exp_pos _)]
    refine (Real.exp_le_exp.mpr hx'').trans ?_
    rw [Real.exp_log (by positivity)]
    nlinarith

end TetrominoDeposition.Sh.AnchorTest
