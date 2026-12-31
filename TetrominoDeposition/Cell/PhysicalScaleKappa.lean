/-
Le Chen. Convexity and growth of the speed gain kappa = v - v 0. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PhysicalScaleTarget
public import TetrominoDeposition.Cell.EvenVelocity
public import TetrominoDeposition.Cell.SpeedTilt
public import Mathlib.Analysis.Convex.Slope

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace TetrominoDeposition.Cell

open Graphical Shells.Variables

namespace PhysicalScale

lemma kappa_zero (v : ℝ → ℝ) : kappa v 0 = 0 := by
  simp [kappa]

lemma kappa_convex {v : ℝ → ℝ} (hv : ConvexOn ℝ Set.univ v) :
    ConvexOn ℝ Set.univ (kappa v) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h := hv.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  dsimp [kappa] at h ⊢
  linear_combination h + v 0 * hab

lemma kappa_continuous {v : ℝ → ℝ}
    (hlip : ∀ x y : ℝ, |v x - v y| ≤ 96 * Real.exp 1 * |x - y|) :
    Continuous (kappa v) := by
  have hl : LipschitzWith ⟨96 * Real.exp 1, by positivity⟩ v :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq, Real.dist_eq]
      change |v x - v y| ≤ (96 * Real.exp 1) * |x - y|
      exact hlip x y
  exact hl.continuous.sub continuous_const

/-- The secant slope κ(x)/x is nondecreasing on (0, ∞). -/
lemma kappa_ratio_le {v : ℝ → ℝ} (hv : ConvexOn ℝ Set.univ v)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    kappa v a / a ≤ kappa v b / b := by
  have h := (kappa_convex hv).secant_mono (Set.mem_univ (0 : ℝ)) (Set.mem_univ a)
    (Set.mem_univ b) (ne_of_gt ha) (ne_of_gt (lt_of_lt_of_le ha hab)) hab
  simp only [kappa_zero, sub_zero] at h
  exact h

/-- κ is nondecreasing on (0, ∞). -/
lemma kappa_monoOn {v : ℝ → ℝ} (hv : ConvexOn ℝ Set.univ v)
    (hpos : StrictSpeedGain v) : MonotoneOn (kappa v) (Set.Ioi 0) := by
  intro a ha b hb hab
  have hkb : 0 < kappa v b := hpos b (lt_of_lt_of_le ha hab)
  have hr : kappa v a * b ≤ kappa v b * a :=
    (div_le_div_iff₀ ha (lt_of_lt_of_le ha hab)).mp (kappa_ratio_le hv ha hab)
  exact le_of_mul_le_mul_right (le_trans hr (mul_le_mul_of_nonneg_left hab hkb.le)) hb

/-- g(x) = x κ(x) is strictly increasing on (0, ∞). -/
lemma scaleProd_strictMonoOn {v : ℝ → ℝ} (hv : ConvexOn ℝ Set.univ v)
    (hpos : StrictSpeedGain v) :
    StrictMonoOn (fun x => x * kappa v x) (Set.Ioi 0) := by
  intro a ha b hb hab
  have hmono := kappa_monoOn hv hpos ha hb hab.le
  calc
    a * kappa v a < b * kappa v a := mul_lt_mul_of_pos_right hab (hpos a ha)
    _ ≤ b * kappa v b := mul_le_mul_of_nonneg_left hmono (le_of_lt (lt_of_lt_of_le ha hab.le))

lemma scaleProd_tendsto_zero {v : ℝ → ℝ} (hcont : Continuous (kappa v)) :
    Tendsto (fun x => x * kappa v x) (𝓝[>] 0) (𝓝 0) := by
  have h : ContinuousAt (fun x => x * kappa v x) 0 :=
    continuousAt_id.mul hcont.continuousAt
  simpa using tendsto_nhdsWithin_of_tendsto_nhds h

lemma scaleProd_tendsto_atTop {v : ℝ → ℝ} (hv : ConvexOn ℝ Set.univ v)
    (hpos : StrictSpeedGain v) :
    Tendsto (fun x => x * kappa v x) atTop atTop := by
  have hc : 0 < kappa v 1 := hpos 1 one_pos
  have hpow : Tendsto (fun x : ℝ => x ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)
  have hcx : Tendsto (fun x : ℝ => kappa v 1 * x ^ 2) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc hpow
  refine tendsto_atTop_mono' atTop ?_ hcx
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
  have hr : kappa v 1 * x ≤ kappa v x := by
    have h := kappa_ratio_le hv one_pos hx
    simp only [div_one] at h
    exact (le_div_iff₀ hx0).mp h
  calc
    kappa v 1 * x ^ 2 = x * (kappa v 1 * x) := by ring
    _ ≤ x * kappa v x := mul_le_mul_of_nonneg_left hr hx0.le

/-- Convexity and continuity of v on a marked space transfer to any common velocity v. -/
lemma commonVelocity_props {α : unitInterval} {v : ℝ → ℝ}
    (hv : CommonVelocityOn.{u} α v) :
    ConvexOn ℝ Set.univ v ∧
      ∀ x y : ℝ, |v x - v y| ≤ 96 * Real.exp 1 * |x - y| := by
  obtain ⟨S, mS, P, hP, N, M, hM⟩ := bits_exist.{u} α
  have heq := @hv S mS P hP N M hM
  constructor
  · rw [← heq]
    exact speed_convex (cell_inputs hM) .output
  · intro x y
    have h := speed_tilt (cell_inputs hM) .output x y
    change |velocity P N (marks ∘ M) x - velocity P N (marks ∘ M) y| ≤ _ at h
    rw [heq] at h
    exact h

end PhysicalScale

end TetrominoDeposition.Cell
