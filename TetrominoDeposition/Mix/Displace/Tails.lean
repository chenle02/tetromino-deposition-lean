/-
Le Chen. L:mix-a7, step 2: tails at the scale of the path test. The
larger of the two scores tilted by ±l/2 controls the flat score and the starts of its winners,
and its law does not change with the time and the site. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Displace.Tests
public import TetrominoDeposition.Ages.SlabScore
public import TetrominoDeposition.Cell.FixedSecondPath
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Mix.Displace

open Graphical Cell
open Ages (Diagram)
open Ages.SpeedInputProof (score_int)

universe v

variable {S : Type v} [MeasurableSpace S] (X : Diagram S)

/-- The larger of the two scores with the slopes ±l/2. -/
def top (l a r : ℝ) (y : ℤ) (ω : S) : ℝ := max (X.score a r (l/2) y ω) (X.score a r (-(l/2)) y ω)

lemma top_int (l a r : ℝ) (y : ℤ) : Integrable (top X l a r y) X.law :=
  (score_int X a r (l/2) y).sup (score_int X a r (-(l/2)) y)

lemma good_ae : ∀ᵐ ω ∂X.law, good (X.N ω) ∧ exactDepth (X.N ω) := search_event X.clocks.1

variable {X}

/-- A path at slope zero with its penalty is at most the larger tilted score. -/
lemma le_top {ω : S} (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) {l a r q : ℝ} {x y : ℤ}
    (h : X.HasScore a r 0 x y ω q) : q + l/2 * |(x:ℝ) - y| ≤ top X l a r y ω := by
  have h₁ := (h.add_tilt (l/2)).le_score hn hd
  have h₂ := (h.sub_tilt (l/2)).le_score hn hd
  rw [zero_add] at h₁
  rw [zero_sub] at h₂
  rcases le_total 0 ((x:ℝ) - y) with hx | hx
  · rw [abs_of_nonneg hx]; exact h₁.trans (le_max_left _ _)
  · rw [abs_of_nonpos hx]
    refine le_trans (le_of_eq (by ring)) (h₂.trans (le_max_right _ _))

/-- The larger tilted score is the value of some path with at most its penalty. -/
lemma top_path {ω : S} (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) {l : ℝ} (hl : 0 ≤ l)
    (a r : ℝ) (y : ℤ) : ∃ (x : ℤ) (q : ℝ), X.HasScore a r 0 x y ω q ∧
      top X l a r y ω ≤ q + l/2 * |(x:ℝ) - y| := by
  have hl' : 0 ≤ l/2 := by linarith
  rcases max_cases (X.score a r (l/2) y ω) (X.score a r (-(l/2)) y ω) with h | h
  · obtain ⟨x,hx⟩ := Diagram.score_winner hn hd a r (l/2) y
    refine ⟨x,_,hx.tilt 0,?_⟩
    rw [top,h.1]
    have := mul_le_mul_of_nonneg_left (le_abs_self ((x:ℝ) - y)) hl'
    linarith only [this]
  · obtain ⟨x,hx⟩ := Diagram.score_winner hn hd a r (-(l/2)) y
    refine ⟨x,_,hx.tilt 0,?_⟩
    rw [top,h.1]
    have := mul_le_mul_of_nonneg_left (neg_abs_le ((x:ℝ) - y)) hl'
    linarith only [this]

variable (X)

/-- The law of the scores at one age, for a set of values at two slopes. -/
lemma pair_law (a r : ℝ) (y : ℤ) (u w : ℝ) {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    X.law.real {ω | (X.score 0 r u y ω,X.score 0 r w y ω) ∈ B} =
      X.law.real {ω | (X.score a r u 0 ω,X.score a r w 0 ω) ∈ B} := by
  have hm (z : ℤ) : Measurable (fun F : ℝ → ℝ → ℤ → ℝ => (F r u z,F r w z)) :=
    measurable_id.eval.eval.eval.prodMk measurable_id.eval.eval.eval
  have h₁ := (X.score_field_law Speed.lineInput.{v} 0 y).comp (hm 0)
  have h₂ := (X.score_field_law Speed.lineInput.{v} a 0).comp (hm 0)
  have h := congrArg ENNReal.toReal ((h₁.trans h₂.symm).measure_mem_eq hB)
  simp only [Function.comp_def,zero_add,add_zero] at h
  exact h

/-- A bound by inclusion outside a null set. -/
lemma mono_good {E F : Set S}
    (h : ∀ ω, good (X.N ω) → exactDepth (X.N ω) → ω ∈ E → ω ∈ F) : X.law.real E ≤ X.law.real F :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (by
    filter_upwards [good_ae X] with ω hω
    exact h ω hω.1 hω.2))

variable {c C s l K : ℝ}

/-- The upper tail of the larger tilted score at every age, time and site. -/
lemma top_tail (ht : X.Tails c C 0 s l K 0) (hl : 0 < l) (hK : 0 < K) {r : ℝ} (hr : 0 ≤ r)
    (hrs : r ≤ s) (y : ℤ) {z : ℝ} (hz : 1 ≤ z) :
    X.law.real {ω | z * K < top X l 0 r y ω - r * X.speed 0} ≤ C * Real.exp (-(c * z)) := by
  have hB : MeasurableSet {p : ℝ × ℝ | z * K < max p.1 p.2 - r * X.speed 0} :=
    measurableSet_lt measurable_const
      ((measurable_fst.max measurable_snd).sub measurable_const)
  have e := pair_law X (s-r) r y (l/2) (-(l/2)) hB
  have h := (ht s le_rfl z hz).1 0 0 le_rfl (by rw [sub_self]; positivity)
  rw [neg_mul] at h
  refine (le_of_eq e).trans (le_trans (mono_good X fun ω hn hd hω => ?_) h)
  obtain ⟨x,q,hx,hq⟩ := top_path hn hd hl.le (s-r) r 0
  refine ⟨r,⟨hr,hrs⟩,0,⟨le_rfl,le_rfl⟩,x,q,hx,?_⟩
  change z * K < top X l (s-r) r 0 ω - r * X.speed 0 at hω
  rw [zero_mul,sub_zero]
  linarith only [hω,hq]

/-- The lower tail of the flat score at every age and site. -/
lemma low_tail (ht : X.Tails c C 0 s l K 0) {r : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (y : ℤ)
    {z : ℝ} (hz : 1 ≤ z) :
    X.law.real {ω | z * K < r * X.speed 0 - X.score 0 r 0 y ω} ≤ C * Real.exp (-(c * z)) := by
  have hB : MeasurableSet {p : ℝ × ℝ | z * K < r * X.speed 0 - p.1} :=
    measurableSet_lt measurable_const (measurable_const.sub measurable_fst)
  have h := (ht s le_rfl z hz).2 r ⟨hr,hrs⟩
  rw [neg_mul] at h
  exact (le_of_eq (pair_law X (s-r) r y 0 0 hB)).trans h

/-- The two-sided tail of the flat score. -/
lemma flat_tail (ht : X.Tails c C 0 s l K 0) (hl : 0 < l) (hK : 0 < K) {r : ℝ} (hr : 0 ≤ r)
    (hrs : r ≤ s) (y : ℤ) {z : ℝ} (hz : 1 ≤ z) :
    X.law.real {ω | z * K < |X.score 0 r 0 y ω - r * X.speed 0|} ≤
      2 * C * Real.exp (-(c * z)) := by
  refine le_trans (mono_good X (F := {ω | z * K < top X l 0 r y ω - r * X.speed 0} ∪
    {ω | z * K < r * X.speed 0 - X.score 0 r 0 y ω}) fun ω hn hd hω => ?_)
    ((measureReal_union_le _ _).trans ((add_le_add (top_tail X ht hl hK hr hrs y hz)
      (low_tail X ht hr hrs y hz)).trans_eq (by ring)))
  have hω' : z * K < |X.score 0 r 0 y ω - r * X.speed 0| := hω
  rcases lt_abs.1 hω' with h | h
  · left
    obtain ⟨x,hx⟩ := Diagram.score_winner hn hd 0 r 0 y
    have h₁ := le_top hn hd (l := l) hx
    have h₂ : 0 ≤ l/2 * |(x:ℝ) - y| := by positivity
    change z * K < top X l 0 r y ω - r * X.speed 0
    linarith only [h,h₁,h₂]
  · right
    change z * K < r * X.speed 0 - X.score 0 r 0 y ω
    linarith only [h]

/-- A flat winner to y that starts far from y. -/
def farAt (r R : ℝ) (y : ℤ) : Set S :=
  {ω | ∃ x : ℤ, R < |(x:ℝ) - y| ∧ X.HasScore 0 r 0 x y ω (X.score 0 r 0 y ω)}

lemma farAt_zero (r R : ℝ) : farAt X r R 0 = startsFar X r R := by
  simp only [farAt,startsFar,Int.cast_zero,sub_zero]

/-- The tail for the starts of all flat winners. -/
lemma far_tail (ht : X.Tails c C 0 s l K 0) (hl : 0 < l) (hK : 0 < K) {r : ℝ} (hr : 0 ≤ r)
    (hrs : r ≤ s) (y : ℤ) {z : ℝ} (hz : 1 ≤ z) :
    X.law.real (farAt X r (4 * z * (K/l)) y) ≤ 2 * C * Real.exp (-(c * z)) := by
  refine le_trans (mono_good X (F := {ω | z * K < top X l 0 r y ω - r * X.speed 0} ∪
    {ω | z * K < r * X.speed 0 - X.score 0 r 0 y ω}) fun ω hn hd hω => ?_)
    ((measureReal_union_le _ _).trans ((add_le_add (top_tail X ht hl hK hr hrs y hz)
      (low_tail X ht hr hrs y hz)).trans_eq (by ring)))
  obtain ⟨x,hx,hw⟩ := hω
  refine or_iff_not_imp_right.2 fun hh => ?_
  have hh' : r * X.speed 0 - X.score 0 r 0 y ω ≤ z * K := not_lt.1 hh
  have h₁ := le_top hn hd (l := l) hw
  have h₂ := mul_lt_mul_of_pos_left hx (half_pos hl)
  have e : l/2 * (4 * z * (K/l)) = 2 * (z * K) := by field_simp; ring
  rw [e] at h₂
  change z * K < top X l 0 r y ω - r * X.speed 0
  linarith only [h₁,h₂,hh']

/-- The mean of a variable with an exponential upper tail. -/
lemma mean_of_tail {P : Measure S} [IsProbabilityMeasure P] {Y : S → ℝ} (hY : Integrable Y P)
    {K c C : ℝ} (hK : 0 < K) (hc : 0 < c) (hC : 0 ≤ C)
    (ht : ∀ z : ℝ, 1 ≤ z → P.real {ω | z * K < Y ω} ≤ C * Real.exp (-(c * z))) :
    ∫ ω, Y ω ∂P ≤ 2 * (1 + 2*C/c^2) * K := by
  set L := 1 + 2*C/c^2 with hL
  have h0 : 0 ≤ 2*C/c^2 := by positivity
  have hL1 : 1 ≤ L := by linarith only [h0,hL]
  have hLs : 2*C/c^2 ≤ L^2 := by nlinarith only [h0,hL]
  have hKL : 0 < K * L := by positivity
  obtain ⟨i,h⟩ := Chord.layer_moment (μ := P) (Y := fun ω => max (Y ω) 0)
    (hY.aemeasurable.max aemeasurable_const) (fun ω => le_max_right _ _) (p := 1) (by simp) hKL
    (fun r hr => by
      have hr0 : 0 < r := hKL.trans hr
      have hz : 1 ≤ r/K := by rw [le_div_iff₀ hK]; nlinarith only [hr,hL1,hK]
      have hsub : {ω | r < max (Y ω) 0} ⊆ {ω | r/K*K < Y ω} := fun ω hω => by
        change r/K*K < Y ω
        rw [div_mul_cancel₀ r hK.ne']
        exact (lt_max_iff.1 hω).resolve_right hr0.not_gt
      have hrp : r^(-2:ℝ) = 1/r^2 := by rw [Real.rpow_neg hr0.le,one_div]; norm_cast
      rw [hrp]
      calc _ ≤ 2*C/c^2 / (r/K)^2 := ((measureReal_mono hsub).trans (ht (r/K) hz)).trans
            (FixedSecond.exp_sq hc hC (by positivity))
        _ = 2*C/c^2 * K^2 / r^2 := by field_simp
        _ ≤ L^2 * K^2 / r^2 := by gcongr
        _ = 1 * (K*L)^2 * (1/r^2) := by ring)
  refine (integral_mono hY i fun ω => le_max_left _ _).trans (h.trans_eq (by ring))

/-- The mean of the larger tilted score. -/
lemma top_mean (ht : X.Tails c C 0 s l K 0) (hc : 0 < c) (hC : 0 ≤ C) (hl : 0 < l) (hK : 0 < K)
    {r : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    ∫ ω, top X l 0 r 0 ω ∂X.law ≤ r * X.speed 0 + 2 * (1 + 2*C/c^2) * K := by
  have h := mean_of_tail ((top_int X l 0 r 0).sub (integrable_const (r * X.speed 0))) hK hc hC
    fun z hz => top_tail X ht hl hK hr hrs 0 hz
  simp only [Pi.sub_apply] at h
  rw [integral_sub (top_int X l 0 r 0) (integrable_const _),integral_const,probReal_univ,
    one_smul] at h
  linarith only [h]

end TetrominoDeposition.Mix.Displace
