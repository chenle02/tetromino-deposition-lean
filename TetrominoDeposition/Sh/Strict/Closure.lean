/-
Le Chen. T:sh-order, Q3 (E3 of P:sh-equilibrium): the saving in the mean, the strictly convex
speed with a Hölder derivative, the exponential tail of the gradients and the common past at
each slope near zero. Some inputs are hypotheses here, proved in other files. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Strict.SpeedBend
public import TetrominoDeposition.Sh.Strict.Ladder
public import TetrominoDeposition.Sh.Strict.CommonPast
public import TetrominoDeposition.Sh.Equilibrium.Parts
public import TetrominoDeposition.Sh.Speed.Assembly
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Strict

open Graphical Cell _root_.TetrominoDeposition.Speed Equilibrium

universe u

lemma Bent.mono {g g' : ℝ → ℝ} {lo hi lo' hi' C β : ℝ} (h : Bent g g' lo hi C β) (h1 : lo ≤ lo')
    (h2 : hi' ≤ hi) : Bent g g' lo' hi' C β :=
  have s : Icc lo' hi' ⊆ Icc lo hi := Icc_subset_Icc h1 h2
  ⟨h.convex.subset s (convex_Icc _ _), fun x hx => h.deriv x (s hx),
    fun x hx y hy => h.holder x (s hx) y (s hy)⟩

/-- A strictly convex function on [-h,h] is affine near no interior point. -/
lemma not_affine {g : ℝ → ℝ} {h e : ℝ} (hg : StrictConvexOn ℝ (Icc (-h) h) g) (he : |e| < h) :
    NotInteriorAffine g e := by
  rintro ⟨x, y, m, c, hx, hy, aff⟩
  obtain ⟨e1, e2⟩ := abs_lt.1 he
  set p := max x (-h) with hp
  set q := min y h with hq
  have p1 : p < e := max_lt hx e1
  have q1 : e < q := lt_min hy e2
  have hpI : p ∈ Icc (-h) h := ⟨le_max_right _ _, by linarith⟩
  have hqI : q ∈ Icc (-h) h := ⟨by linarith, min_le_right _ _⟩
  have k := hg.2 hpI hqI (by linarith : p ≠ q) (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have px : x ≤ p := le_max_left _ _
  have qy : q ≤ y := min_le_left _ _
  simp only [smul_eq_mul] at k
  rw [aff p ⟨px, by linarith⟩, aff q ⟨by linarith, qy⟩,
    aff (1/2*p + 1/2*q) ⟨by linarith, by linarith⟩] at k
  linarith

/-- The clauses are not vacuous for any reason but the lack of clocks: without clocks in the
universe a parabola serves. -/
lemma near_empty (ex : ¬ ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (_ : IsProbabilityMeasure P) (N : Ω → Counts), Clocks P N) : AnchorNearZero.{u} := by
  have no {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {N : Ω → Counts} (h : Clocks P N) : False := ex ⟨Ω, inferInstance, P, inferInstance, N, h⟩
  refine ⟨1, 1, 2, 1, fun x => x^2, one_pos, one_pos, two_pos, one_pos,
    fun Ω _ P _ N hN => (no hN).elim, ⟨?_, ⟨fun x => 2*x, fun x _ => ?_, fun x _ y _ => ?_⟩, ?_⟩,
    fun e _ => ?_⟩
  · exact (Even.strictConvexOn_pow (by decide) (by norm_num)).subset (subset_univ _) (convex_Icc _ _)
  · simpa using hasDerivAt_pow 2 x
  · rw [Real.rpow_one, ← mul_sub, abs_mul, abs_of_pos two_pos]
  · intro e he _
    have h2 : 0 < e^2 := by rw [← sq_abs]; positivity
    refine ⟨by simpa using h2, ?_⟩
    rw [show (1:ℝ) + 1 = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    norm_num
    linarith
  · obtain ⟨ν, a, b⟩ := Equilibrium.attained_empty (e^2) e ex
    exact ⟨ν, a, b, fun Ω _ P _ N hN => (no hN).elim⟩

/-- **The clauses near slope zero.** -/
theorem anchorNearZero (hV : ChordVarianceTest.{u}) (hJ : LineVariance.EveryJarLower.{u})
    (hR : AnchorSpeedRays.{u}) : AnchorNearZero.{u} := by
  by_cases ex : ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (_ : IsProbabilityMeasure P) (N : Ω → Counts), Clocks P N
  swap
  · exact near_empty ex
  have hC : AnchorConcentration.{u} := anchorConcentration anchorLayer Sh.Speed.comparison
  obtain ⟨g, hg⟩ := speed_exists anchorSpeeds.{u}
  obtain ⟨a, β, C₁, ha, hβ, hC₁, near⟩ := speed_bent hV hJ hC hR hg
  obtain ⟨Ω₀, _, P₀, _, N₀, hN₀⟩ := ex
  obtain ⟨bent, holder⟩ := near Ω₀ P₀ N₀ hN₀
  obtain ⟨c₁, q, w, b, σ, rungs⟩ := rungs_exist (bent.mono (lo' := a) (hi' := 2*a) (by linarith)
    (by linarith)) hC₁ hβ (by linarith)
  obtain ⟨C₂, c, hC₂, hc, tail⟩ := bond_tail hC hg rungs ha.le
  have grow {x : ℝ} (hx : 0 ≤ x) : C₁ * x ≤ max C₁ C₂ * x :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hx
  refine ⟨a, β, max C₁ C₂, c, g, ha, hβ, lt_max_of_lt_left hC₁, hc, ?_, ?_, ?_⟩
  · intro Ω _ P _ N hN
    refine ⟨(hg Ω P N hN).1, fun t e x he hx => (tail Ω P N hN t e x he hx).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  · obtain ⟨s1, ⟨g', s2, s3⟩, s4⟩ := holder
    exact ⟨s1, ⟨g', s2, fun x hx y hy => (s3 x hx y hy).trans (grow (by positivity))⟩,
      fun e h0 h1 => ⟨(s4 e h0 h1).1, (s4 e h0 h1).2.trans (grow (by positivity))⟩⟩
  · intro e he
    have heh : |e| < 4*a := by linarith
    obtain ⟨ν, hν, gain⟩ := anchorSlopeLaws.{u} g (fun Ω _ P _ N hN => (hg Ω P N hN).1) e
      (not_affine bent.convex heh)
    have := hν.1
    refine ⟨ν, hν, gain, fun Ω _ P _ N hN r _ hr i => ?_⟩
    exact past_norm hν hN hc (fun ε hε => past_measure hC hg bent hC₁ hβ heh hν hN hε)
      (fun t x hx => tail Ω P N hN t e x he hx) hr i

/-- **E3 of P:sh-equilibrium.** -/
theorem anchorStrict (hV : ChordVarianceTest.{u}) (hJ : LineVariance.EveryJarLower.{u})
    (hR : AnchorSpeedRays.{u}) : AnchorStrict.{u} :=
  ⟨tiltedColumnMean hV hJ, anchorNearZero hV hJ hR⟩

end TetrominoDeposition.Sh.Strict
