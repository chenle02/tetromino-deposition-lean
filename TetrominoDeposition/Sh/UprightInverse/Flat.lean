/-
Le Chen. I9, L:sh-i9, Chapter 20. Adapted from Sh/InverseScale/Flat.lean for the bar with
move reward 3/4.
-/
module

public import TetrominoDeposition.Sh.UprightInverse.Root
public import TetrominoDeposition.Sh.UprightInverse.MeetPaths
public import TetrominoDeposition.Sh.UprightSpatialMomentsTarget
public import TetrominoDeposition.Sh.UprightScales.PartsTarget
public import TetrominoDeposition.Cell.SpatialOscillationClosure
import TetrominoDeposition.Mix.Frac.ScoreLimit
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Inverse

open Graphical Cell

universe u

variable {n : Counts}

/-- The best score of a path to zero from the line of slope u. -/
def tilt (n : Counts) (t : Time) (u : ℝ) : ℝ := run (3/4) n full 0 (fun x => u * x) t 0

lemma tilt_zero (n : Counts) (t : Time) : tilt n t 0 = flat n t 0 := by
  have e : (fun x : ℤ => (0 : ℝ) * x) = 0 := by ext; simp
  rw [tilt, e, flat]

lemma score_tilt (hn : good n) (t : Time) (u : ℝ) :
    score (3/4) n full 0 (initialWindow t) .output u = tilt n t u := by
  have h := incoming (ρ := (3/4)) hn full 0 (initialWindow t) u
  rw [Int.cast_zero, mul_zero, sub_zero] at h
  exact h.symm

lemma score_flat (hn : good n) (t : Time) (y : ℤ) :
    score (3/4) n full y (initialWindow t) .output 0 = flat n t y := by
  have h := incoming (ρ := (3/4)) hn full y (initialWindow t) 0
  have e : (fun x : ℤ => (0 : ℝ) * x) = 0 := by ext; simp
  rw [zero_mul, sub_zero, e] at h
  exact h.symm

lemma run_meas (h : Profile ℝ) (t : Time) (y : ℤ) :
    Measurable fun n => run (3/4) n full 0 h t y := by
  obtain ⟨read, hr, he⟩ := causal (3/4) 0 t y
  simp only [run, he]
  exact hr.comp (((measurable_stopped _).comp
    (measurable_id.prodMk measurable_const)).prodMk measurable_const)

lemma flat_meas (t : Time) (y : ℤ) : Measurable fun n => flat n t y := run_meas 0 t y

lemma tilt_meas (t : Time) (u : ℝ) : Measurable fun n => tilt n t u := run_meas _ t 0

lemma flat_start (hn : good n) (y : ℤ) : flat n 0 y = 0 := by
  obtain ⟨x, cs, q, h, e⟩ := flat_winner hn 0 y
  rw [← e]
  cases h with
  | stop => simp [reward]
  | step hu => exact (hu.1.not_ge hu.2).elim

/-- A flat winner bounds the two tilted scores from below. -/
lemma tilt_ge (hn : good n) {t : Time} {x q : ℤ} {cs : List ℤ}
    (h : Route n (marks full) 0 0 (Ioc 0 t) cs x q) (u : ℝ) :
    reward (3/4) cs + u * x ≤ tilt n t u :=
  (run_max (ρ := (3/4)) (b := full) hn _).2
    ⟨x, _, cs, ⟨⟨q, h⟩, rfl⟩, by rw [add_comm]⟩

lemma tilt_pair (hn : good n) (t : Time) (u : ℝ) :
    2 * flat n t 0 ≤ tilt n t u + tilt n t (-u) := by
  obtain ⟨x, cs, q, h, e⟩ := flat_winner hn t 0
  have h₁ := tilt_ge hn h u
  have h₂ := tilt_ge hn h (-u)
  rw [e] at h₁ h₂
  linarith

section Laws

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

/-- All rate-one clocks have one law. -/
lemma same_clocks {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {N' : Ω' → Counts} (h : Clocks P N) (h' : Clocks Q N') : IdentDistrib N N' P Q :=
  ⟨h.1.aemeasurable, h'.1.aemeasurable, Mix.Frac.clock_law h h'⟩

lemma good_ae (h : Clocks P N) : ∀ᵐ ω ∂P, good (N ω) := (depth_and_good h).2

lemma anchor_flat (h : Clocks P N) (t : Time) (y : ℤ) :
    Upright.field N t 0 y =ᵐ[P] fun ω => flat (N ω) t y := by
  filter_upwards [good_ae h] with ω hn using score_flat hn t y

lemma anchor_tilt (h : Clocks P N) (t : Time) (u : ℝ) :
    Upright.field N t u 0 =ᵐ[P] fun ω => tilt (N ω) t u := by
  filter_upwards [good_ae h] with ω hn using score_tilt hn t u

end Laws

section Layer

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

lemma score_same (hL : AnchorLaws.{u}) (h : Clocks P N) (t : Time) (y : ℤ) :
    IdentDistrib (fun ω => score (3/4) (N ω) full y (initialWindow t) .output 0)
      (fun ω => score (3/4) (N ω) full 0 (initialWindow t) .output 0) P P := by
  let f := fun X : AnchorField => (X 0 (initialWindow t)).2 .output 0
  have mf : Measurable f := by fun_prop
  have e := ((hL (3/4) ⟨by norm_num, by norm_num⟩ Ω P N h).1 y).comp mf
  simp only [comp_def, f, Graphical.shift, zero_add] at e
  exact e

lemma flat_same (hL : AnchorLaws.{u}) (h : Clocks P N) (t : Time) (y : ℤ) :
    IdentDistrib (fun ω => flat (N ω) t y) (fun ω => flat (N ω) t 0) P P := by
  have e (z : ℤ) : (fun ω => score (3/4) (N ω) full z (initialWindow t) .output 0) =ᵐ[P]
      fun ω => flat (N ω) t z := anchor_flat h t z
  have hm (z : ℤ) : AEMeasurable (fun ω => flat (N ω) t z) P :=
    ((flat_meas t z).comp h.1).aemeasurable
  exact (IdentDistrib.of_ae_eq (hm y) (e y).symm).trans
    ((score_same hL h t y).trans (IdentDistrib.of_ae_eq ((hm 0).congr (e 0).symm) (e 0)))

/-- The increment from y is the increment from zero. -/
lemma step_same (hL : AnchorLaws.{u}) (h : Clocks P N) (t : Time) (y : ℤ) (m : ℕ) :
    IdentDistrib (fun ω => flat (N ω) t (y + m) - flat (N ω) t y)
      (fun ω => Upright.field N t 0 m ω - Upright.field N t 0 0 ω) P P := by
  let f := fun X : AnchorField =>
    (X m (initialWindow t)).2 .output 0 - (X 0 (initialWindow t)).2 .output 0
  have mf : Measurable f := by fun_prop
  have e := ((hL (3/4) ⟨by norm_num, by norm_num⟩ Ω P N h).1 y).comp mf
  simp only [comp_def, f, Graphical.shift, zero_add] at e
  have h₁ : (fun ω => flat (N ω) t (y + m) - flat (N ω) t y) =ᵐ[P] fun ω =>
      score (3/4) (N ω) full (m + y) (initialWindow t) .output 0 -
        score (3/4) (N ω) full y (initialWindow t) .output 0 := by
    filter_upwards [good_ae h] with ω hn
    rw [score_flat hn, score_flat hn, add_comm]
  exact (IdentDistrib.of_ae_eq
    (((flat_meas t _).comp h.1).sub ((flat_meas t _).comp h.1)).aemeasurable h₁).trans e

omit [IsProbabilityMeasure P] in
/-- An Lq norm as a moment bound. -/
lemma moment_of_norm {X : Ω → ℝ} {q C w : ℝ} (hq : 1 ≤ q) (hC : 0 ≤ C) (hw : 0 ≤ w)
    (hX : MemLp X (ENNReal.ofReal q) P) (h : lpNorm X (ENNReal.ofReal q) P ≤ C * w) :
    Endgame.Moment P X q (C ^ q) w := by
  have q0 : 0 < q := by linarith
  have p0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr q0).ne'
  have hr : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal q0.le
  have hi : Integrable (fun ω => |X ω| ^ q) P := by
    have := hX.integrable_norm_rpow p0 ENNReal.ofReal_ne_top
    rwa [hr] at this
  refine ⟨hX.aestronglyMeasurable.aemeasurable, hi, ?_⟩
  rw [lpNorm_eq_integral_norm_rpow_toReal p0 ENNReal.ofReal_ne_top hX.aestronglyMeasurable,
    hr] at h
  have h0 : 0 ≤ ∫ ω, |X ω| ^ q ∂P := integral_nonneg fun ω => by positivity
  have h' := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) h q0.le
  rwa [← Real.rpow_mul h0, inv_mul_cancel₀ q0.ne', Real.rpow_one, Real.mul_rpow hC hw] at h'

/-- I8 for the flat height at every centre and every age. -/
lemma flat_moments (hL : AnchorLaws.{u}) {C : ℝ → ℝ} (hC : ∀ q, 1 ≤ q → 0 < C q)
    (hV : FlatBounds.{u} C) (h : Clocks P N) {t : Time} (ht : 0 < t) :
    SpatialMoments P (fun ω => flat (N ω) t) (fun p => C p ^ (p : ℝ)) := by
  intro p hp y m hm
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  obtain ⟨h₁, h₂⟩ := hV p hp' m hm Ω P N h t ht
  obtain ⟨m₁, i₁, b₁⟩ := moment_of_norm hp' (hC p hp').le (Real.sqrt_nonneg _) h₁ h₂
  have hd := step_same hL h t y m
  have hd' := hd.comp (show Measurable fun x : ℝ => |x| ^ (p : ℝ) by fun_prop)
  exact ⟨hd.aemeasurable_fst, hd'.integrable_iff.mpr i₁, hd'.integral_eq.trans_le b₁⟩

/-- E:sh-variance-9 for the flat height. -/
lemma flat_osc {C : ℝ → ℝ} (hC : ∀ q, 1 ≤ q → 0 < C q) (hV : FlatBounds.{u} C)
    (hL : AnchorLaws.{u}) {q : ℝ} (hq : 1 ≤ q) : ∃ A : ℝ, 0 < A ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t : Time, 0 < t → ∀ m : ℕ, 1 ≤ m → ∀ y : ℤ,
        Endgame.Moment P (fun ω => Gaussian.oscillation m y (flat (N ω) t)) q A (Real.sqrt m) := by
  obtain ⟨A, hA, H⟩ := spatialOscillation.{u}.1 (fun p => C p ^ (p : ℝ)) q hq
  exact ⟨A, hA, fun Ω _ P _ N h t ht m hm y =>
    H Ω P (fun ω => flat (N ω) t) (flat_moments hL hC hV h ht) m hm y⟩

/-- Second moments are bounded on bounded time intervals. -/
lemma flat_square (hM : AnchorMoments.{u}) (R : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t : Time, (t : ℝ) ≤ R →
        MemLp (fun ω => flat (N ω) t 0) 2 P ∧
          (eLpNorm (fun ω => flat (N ω) t 0) 2 P).toReal ≤ C := by
  obtain ⟨C, hC, H⟩ := hM.1 2 R
  refine ⟨C, hC, fun Ω _ P _ N h t ht => ?_⟩
  have hs : (span (initialWindow t) : ℝ) ≤ R := by simpa [span, initialWindow] using ht
  obtain ⟨h₁, h₂⟩ := (H (3/4) ⟨by norm_num, by norm_num⟩ Ω P N h (initialWindow t) hs).1 0 .output 0
  have e : (fun ω => score (3/4) (N ω) full 0 (initialWindow t) .output 0) =ᵐ[P]
    fun ω => flat (N ω) t 0 := anchor_flat h t 0
  rw [ENNReal.coe_ofNat] at h₁ h₂
  rw [eLpNorm_congr_ae e, abs_zero, add_zero, mul_one] at h₂
  exact ⟨(memLp_congr_ae e).mp h₁, ENNReal.toReal_le_of_le_ofReal hC.le h₂⟩

end Layer

end TetrominoDeposition.Sh.Upright.Inverse
