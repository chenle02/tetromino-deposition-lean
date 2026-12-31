/-
Le Chen. Clause 6 of T:mix-order at the Brownian endpoint α = 0: the tail of the score about
s g(0) passes from the positive fractions to zero with the same constants. The test is a
continuous function between two thresholds below a. The room between them takes the motion of
the centre s g_α(0), and at the end the lower threshold tends to a. Book, Chapter 1. Unit B of
milestone 4.
-/
module

public import TetrominoDeposition.Mix.FullOrderTarget
import TetrominoDeposition.Mix.FractionZero

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped NNReal Topology

namespace TetrominoDeposition.Mix

universe u

namespace FullOrderTail

/-- A continuous test between two distances from b. -/
lemma bump (b : ℝ) {l m : ℝ} (h : l < m) : ∃ F : ℝ → ℝ, Continuous F ∧ (∀ x, 0 ≤ F x) ∧
    (∀ x, F x ≤ 1) ∧ (∀ x, m ≤ |x - b| → F x = 1) ∧ ∀ x, |x - b| ≤ l → F x = 0 := by
  have hd : 0 < m - l := sub_pos.2 h
  refine ⟨fun x => max 0 (min 1 ((|x - b| - l) / (m - l))), by fun_prop,
    fun x => le_max_left _ _, fun x => max_le zero_le_one (min_le_left _ _), fun x hx => ?_,
    fun x hx => ?_⟩
  · have : 1 ≤ (|x - b| - l) / (m - l) := (one_le_div hd).2 (by linarith)
    simp [min_eq_left this]
  · have : (|x - b| - l) / (m - l) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
    exact max_eq_left ((min_le_right _ _).trans this)

/-- At time 0 the flat score of the Brownian model is 0. -/
lemma start {S : Type*} [MeasurableSpace S] {P : Measure S} {G : S → ℝ≥0 → ℝ}
    (h : IsScore 0 0 P G) : ∀ᵐ ω ∂P, G ω 0 = 0 := by
  rcases h with ⟨h, -⟩ | ⟨-, N, W, H, -, hH, e⟩
  · exact absurd h (lt_irrefl _)
  · filter_upwards [hH.2] with ω hω
    rw [e, (hω 0).1, zero_mul]

end FullOrderTail

open FullOrderTail FractionZero

/-- **Clause 6 at fraction zero**, for all constants. -/
theorem scoreTailZero (c C s₀ : ℝ) : ScoreTailZero.{u} c C s₀ := by
  intro L hp
  obtain ⟨k, hk, -⟩ := L.2
  refine ⟨k 0, hk 0, fun S' _ Q _ G' h' s hs a ha => ?_⟩
  obtain ⟨α, S, _, P, _, G, hpos, hα, h⟩ := scores_near.{u}
  choose g hg tail' using fun n => hp (α n) (hpos n)
  have tail (n : ℕ) (b : ℝ) (hb : 0 < b) :
      (P n).real {ω | b * (s : ℝ) ^ (1 / 3 : ℝ) < |G n ω s - s * g n 0|} ≤ C * Real.exp (-c * b) :=
    tail' n (S n) (P n) (G n) (h n) s hs b hb
  have right : 0 ≤ C * Real.exp (-c * a) :=
    measureReal_nonneg.trans (tail 0 a ha)
  rcases eq_or_ne s 0 with rfl | hs0
  · refine le_of_eq_of_le ?_ right
    rw [measureReal_eq_zero_iff]
    refine measure_mono_null (t := {ω | ¬ G' ω 0 = 0}) (fun ω hω => ?_) (ae_iff.1 (start h'))
    intro e
    simp [e] at hω
  have hr : 0 < (s : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  generalize (s : ℝ) ^ (1 / 3 : ℝ) = r at hr tail ⊢
  have centre : Tendsto (fun n => (s : ℝ) * g n 0) atTop (𝓝 (s * k 0 0)) :=
    (speed_limit L hα hg (hk 0) 0).const_mul _
  -- every threshold below a, with its own bound
  have below (a' : ℝ) (h0 : 0 < a') (h1 : a' < a) :
      Q.real {ω | a * r < |G' ω s - s * k 0 0|} ≤ C * Real.exp (-c * a') := by
    obtain ⟨F, cF, F0, F1, one, zero⟩ := bump (s * k 0 0) (l := (a' + a) / 2 * r) (m := a * r)
      (by gcongr; linarith)
    have lim := score_limit L hα h h' s cF
      ⟨1, 0, fun x => by rw [abs_of_nonneg (F0 x)]; simpa using F1 x⟩
    have up : Q.real {ω | a * r < |G' ω s - s * k 0 0|} ≤ ∫ ω, F (G' ω s) ∂Q := by
      have mE : MeasurableSet {ω | a * r < |G' ω s - s * k 0 0|} :=
        measurableSet_lt measurable_const
          (continuous_abs.measurable.comp ((score_measurable h' s).sub_const _))
      rw [← integral_indicator_one mE]
      refine integral_mono ((integrable_const 1).indicator mE) lim.2.1 fun ω => ?_
      by_cases hω : ω ∈ {ω | a * r < |G' ω s - s * k 0 0|}
      · simp [indicator_of_mem hω, one _ (le_of_lt hω)]
      · simp [indicator_of_notMem hω, F0]
    refine up.trans (le_of_tendsto lim.2.2 ?_)
    have room : 0 < (a - a') / 2 * r := by have := sub_pos.2 h1; positivity
    filter_upwards [Metric.tendsto_nhds.1 centre _ room] with n hn
    rw [Real.dist_eq] at hn
    refine le_trans ?_ (tail n a' h0)
    have mE : MeasurableSet {ω | a' * r < |G n ω s - s * g n 0|} :=
      measurableSet_lt measurable_const
        (continuous_abs.measurable.comp ((score_measurable (h n) s).sub_const _))
    rw [← integral_indicator_one mE]
    refine integral_mono (lim.1 n) ((integrable_const 1).indicator mE) fun ω => ?_
    by_cases hω : ω ∈ {ω | a' * r < |G n ω s - s * g n 0|}
    · simp [indicator_of_mem hω, F1]
    · rw [indicator_of_notMem hω, zero]
      have := abs_sub_le (G n ω s) (s * g n 0) (s * k 0 0)
      have : |G n ω s - s * g n 0| ≤ a' * r := le_of_not_gt hω
      linarith
  have lim : Tendsto (fun a' => C * Real.exp (-c * a')) (𝓝[<] a) (𝓝 (C * Real.exp (-c * a))) :=
    (Continuous.tendsto (by fun_prop) a).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto lim (by
    filter_upwards [Ioo_mem_nhdsLT ha] with a' h using below a' h.1 h.2)

end TetrominoDeposition.Mix
