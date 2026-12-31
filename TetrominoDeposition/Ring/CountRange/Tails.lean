/-
Le Chen. Tails at a fixed count against an independent Poisson count. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ComparisonClosure
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Ring.CountRange

universe u

variable {S : Type u} [MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]

/-- The count is independent of the whole sequence, and the sequence is
nondecreasing. Both tails at the fixed count are at most twice the
tails at the Poisson count. -/
lemma tails_le {n : ℕ} {N : S → ℕ} (hN : HasLaw N (poissonMeasure n) Q)
    {X : S → ℕ → ℝ} (hi : IndepFun N X Q)
    (hm : ∀ᵐ ω ∂Q, Monotone (X ω)) (a : ℝ) :
    Q.real {ω | a < X ω n} ≤ 2 * Q.real {ω | a < X ω (N ω)} ∧
      Q.real {ω | X ω n < a} ≤ 2 * Q.real {ω | X ω (N ω) < a} := by
  obtain ⟨hup, hdown, -⟩ := countComparison.{u} n S Q N hN
  -- the two events of the count, each of probability at least one half
  have key : ∀ (E : Set ℕ) (F : Set (ℕ → ℝ)), MeasurableSet F → 1/2 ≤ Q.real (N ⁻¹' E) →
      ∀ G : Set S, (∀ᵐ ω ∂Q, ω ∈ N ⁻¹' E → ω ∈ X ⁻¹' F → ω ∈ G) →
      Q.real (X ⁻¹' F) ≤ 2 * Q.real G := by
    intro E F hF hE G hG
    have hind : Q.real (N ⁻¹' E ∩ X ⁻¹' F) = Q.real (N ⁻¹' E) * Q.real (X ⁻¹' F) :=
by
      simp only [measureReal_def]
      rw [hi.measure_inter_preimage_eq_mul E F (MeasurableSet.of_discrete) hF,
        ENNReal.toReal_mul]
    have hsub : Q.real (N ⁻¹' E ∩ X ⁻¹' F) ≤ Q.real G := by
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [hG] with ω h hω
      exact h hω.1 hω.2
    have h0 : 0 ≤ Q.real (X ⁻¹' F) := measureReal_nonneg
    nlinarith
  refine ⟨?_, ?_⟩
  · refine key {k | n ≤ k} {f | a < f n} (measurableSet_lt measurable_const
      (measurable_pi_apply n)) hup _ ?_
    filter_upwards [hm] with ω hω h1 h2
    exact lt_of_lt_of_le h2 (hω h1)
  · refine key {k | k ≤ n} {f | f n < a} (measurableSet_lt (measurable_pi_apply n)
      measurable_const) hdown _ ?_
    filter_upwards [hm] with ω hω h1 h2
    exact lt_of_le_of_lt (hω h1) h2

/-- Moments from tails by the layer-cake formula: tails at most twice
those of g give a p-th moment at most twice that of g. -/
lemma moment_le_of_tails {f g : S → ℝ} (hf : 0 ≤ᵐ[Q] f) (mf : AEMeasurable f Q)
    (hg : 0 ≤ᵐ[Q] g) (mg : AEMeasurable g Q) {p : ℝ} (hp : 0 < p)
    (h : ∀ t : ℝ, 0 < t → Q.real {ω | t < f ω} ≤ 2 * Q.real {ω | t < g ω}) :
    ∫⁻ ω, ENNReal.ofReal (f ω ^ p) ∂Q ≤ 2 * ∫⁻ ω, ENNReal.ofReal (g ω ^ p) ∂Q := by
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul Q hf mf hp,
    lintegral_rpow_eq_lintegral_meas_lt_mul Q hg mg hp]
  have ht : ∀ t ∈ Ioi (0:ℝ), Q {ω | t < f ω} ≤ 2 * Q {ω | t < g ω} := by
    intro t ht
    have := h t ht
    rw [← ofReal_measureReal (μ := Q), ← ofReal_measureReal (μ := Q),
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal this
  calc ENNReal.ofReal p * ∫⁻ t in Ioi 0, Q {ω | t < f ω} * ENNReal.ofReal (t ^ (p - 1))
      ≤ ENNReal.ofReal p * ∫⁻ t in Ioi 0, 2 * (Q {ω | t < g ω} * ENNReal.ofReal (t ^ (p - 1))) := by
        refine mul_le_mul_right (setLIntegral_mono' (measurableSet_Ioi (a := (0:ℝ)))
          fun t ht' => ?_) _
        rw [← mul_assoc]
        exact mul_le_mul_left (ht t ht') _
    _ = 2 * (ENNReal.ofReal p * ∫⁻ t in Ioi 0, Q {ω | t < g ω} * ENNReal.ofReal (t ^ (p - 1))) := by
        rw [lintegral_const_mul' 2 _ (by simp)]
        ring

/-- The norm form: tails at most twice those of g give an L^q norm at
most 2^(1/q) times that of g. -/
lemma eLpNorm_le_of_tails {f g : S → ℝ} (hf : 0 ≤ᵐ[Q] f) (mf : AEStronglyMeasurable f Q)
    (hg : 0 ≤ᵐ[Q] g) (mg : AEStronglyMeasurable g Q) {q : ℝ} (hq : 1 ≤ q)
    (h : ∀ t : ℝ, 0 < t → Q.real {ω | t < f ω} ≤ 2 * Q.real {ω | t < g ω}) :
    eLpNorm f (ENNReal.ofReal q) Q ≤ 2 ^ (1/q) * eLpNorm g (ENNReal.ofReal q) Q := by
  have hq0 : (0:ℝ) < q := by linarith
  have hp : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp ENNReal.ofReal_ne_top mf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp ENNReal.ofReal_ne_top mg,
    ENNReal.toReal_ofReal hq0.le]
  have conv : ∀ k : S → ℝ, 0 ≤ᵐ[Q] k →
      ∫⁻ x, ‖k x‖ₑ ^ q ∂Q = ∫⁻ x, ENNReal.ofReal (k x ^ q) ∂Q := fun k hk =>
    lintegral_congr_ae (by
      filter_upwards [hk] with x hx
      rw [Real.eNorm_eq_ofReal hx, ENNReal.ofReal_rpow_of_nonneg hx hq0.le])
  rw [conv f hf, conv g hg, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  exact ENNReal.rpow_le_rpow
    (moment_le_of_tails hf mf.aemeasurable hg mg.aemeasurable hq0 h) (by positivity)

end TetrominoDeposition.Ring.CountRange
