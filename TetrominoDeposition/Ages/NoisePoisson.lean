/-
Le Chen. Second moments of Poisson counts: a centred Poisson count has variance equal to its
mean, and a sum of pairwise independent centred counts has variance equal to the sum of the
means. Used for the conditional variance of the additive noise, Book, Chapter 14. Part of the
proof of NoiseSupply.
-/
module

public import TetrominoDeposition.Cell.ReachClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Ages.Noise

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma poisson_lmoments (r : Time) :
    (∫⁻ n, (n:ℝ≥0∞) ∂poissonMeasure r) = r ∧
      (∫⁻ n, (n:ℝ≥0∞)^2 ∂poissonMeasure r) = (r:ℝ≥0∞)^2 + r := by
  have e1 := size_shift r (fun _ => 1)
  simp only [mul_one, lintegral_const, measure_univ] at e1
  refine ⟨e1, ?_⟩
  have e2 := size_shift r (fun n => (n:ℝ≥0∞))
  simp only [sq]
  rw [e2]
  simp only [Nat.cast_add, Nat.cast_one]
  rw [lintegral_add_right _ measurable_const, e1, lintegral_const, measure_univ, mul_one]
  ring

omit [IsProbabilityMeasure P] in
lemma poisson_square {X : Ω → ℕ} {r : Time} (h : HasLaw X (poissonMeasure r) P) :
    Integrable (fun ω => (X ω:ℝ)^2) P ∧ (∫ ω, (X ω:ℝ)^2 ∂P) = (r:ℝ)^2 + r := by
  have hm : AEStronglyMeasurable (fun ω => (X ω:ℝ)^2) P :=
    ((measurable_of_countable (fun n : ℕ => (n:ℝ)^2)).comp_aemeasurable
      h.aemeasurable).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[P] fun ω => (X ω:ℝ)^2 := Eventually.of_forall fun _ => sq_nonneg _
  have hl : (∫⁻ ω, ENNReal.ofReal ((X ω:ℝ)^2) ∂P) = (r:ℝ≥0∞)^2 + r := by
    have hc : (fun ω => ENNReal.ofReal ((X ω:ℝ)^2)) = fun ω => (fun n : ℕ => (n:ℝ≥0∞)^2) (X ω) := by
      funext ω
      rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [hc]
    exact (h.lintegral_comp (measurable_of_countable _).aemeasurable).trans (poisson_lmoments r).2
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal hnn).mpr ?_⟩, ?_⟩
  · rw [hl]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.pow_lt_top ENNReal.coe_lt_top, ENNReal.coe_lt_top⟩
  · rw [integral_eq_lintegral_of_nonneg_ae hnn hm, hl, ENNReal.toReal_add
      (ENNReal.pow_ne_top ENNReal.coe_ne_top) ENNReal.coe_ne_top, ENNReal.toReal_pow,
      ENNReal.coe_toReal]

lemma poisson_centred {X : Ω → ℕ} {r : Time} (h : HasLaw X (poissonMeasure r) P) :
    Integrable (fun ω => (X ω:ℝ) - r) P ∧ (∫ ω, ((X ω:ℝ) - r) ∂P) = 0 ∧
      Integrable (fun ω => ((X ω:ℝ) - r)^2) P ∧ (∫ ω, ((X ω:ℝ) - r)^2 ∂P) = r := by
  obtain ⟨i1, a1⟩ := poisson_average h
  obtain ⟨i2, a2⟩ := poisson_square h
  have he : (fun ω => ((X ω:ℝ) - r)^2) =
      fun ω => ((X ω:ℝ)^2 - (2*r) * (X ω:ℝ)) + (r:ℝ)^2 := by
    funext ω
    ring
  have i3 : Integrable (fun ω => (X ω:ℝ)^2 - (2*r) * (X ω:ℝ)) P := i2.sub (i1.const_mul _)
  refine ⟨i1.sub (integrable_const _), ?_, ?_, ?_⟩
  · rw [integral_sub i1 (integrable_const _), a1, integral_const, probReal_univ, one_smul, sub_self]
  · rw [he]
    exact i3.add (integrable_const _)
  · rw [he, integral_add i3 (integrable_const _), integral_sub i2 (i1.const_mul _),
      integral_const_mul, a1, a2, integral_const, probReal_univ, one_smul]
    ring

/-- Pairwise independent Poisson counts: the centred sum has mean zero
and variance the sum of the means. -/
lemma centred_sum {ι : Type*} (s : Finset ι) {Z : ι → Ω → ℕ} {r : ι → Time}
    (hlaw : ∀ j ∈ s, HasLaw (Z j) (poissonMeasure (r j)) P)
    (hind : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → IndepFun (Z j) (Z k) P) :
    Integrable (fun ω => ∑ j ∈ s, ((Z j ω:ℝ) - r j)) P ∧
      Integrable (fun ω => (∑ j ∈ s, ((Z j ω:ℝ) - r j))^2) P ∧
      (∫ ω, ∑ j ∈ s, ((Z j ω:ℝ) - r j) ∂P) = 0 ∧
      (∫ ω, (∑ j ∈ s, ((Z j ω:ℝ) - r j))^2 ∂P) = ∑ j ∈ s, (r j:ℝ) := by
  classical
  let D : ι → Ω → ℝ := fun j ω => (Z j ω:ℝ) - r j
  have hD (j : ι) (hj : j ∈ s) := poisson_centred (hlaw j hj)
  have hmul (j : ι) (hj : j ∈ s) (k : ι) (hk : k ∈ s) :
      Integrable (fun ω => D j ω * D k ω) P := by
    refine Integrable.mono' ((hD j hj).2.2.1.add (hD k hk).2.2.1)
      ((hD j hj).1.aestronglyMeasurable.mul (hD k hk).1.aestronglyMeasurable)
      (Eventually.of_forall fun ω => ?_)
    simp only [Real.norm_eq_abs, abs_mul, Pi.add_apply]
    nlinarith [sq_abs (D j ω), sq_abs (D k ω), sq_nonneg (|D j ω| - |D k ω|)]
  have hval (j : ι) (hj : j ∈ s) (k : ι) (hk : k ∈ s) :
      (∫ ω, D j ω * D k ω ∂P) = if j = k then (r j:ℝ) else 0 := by
    split_ifs with hjk
    · subst hjk
      simp only [← sq]
      exact (hD j hj).2.2.2
    · have hi : IndepFun (D j) (D k) P :=
        (hind j hj k hk hjk).comp (measurable_of_countable fun n : ℕ => (n:ℝ) - r j)
          (measurable_of_countable fun n : ℕ => (n:ℝ) - r k)
      have := hi.integral_mul_eq_mul_integral (hD j hj).1.aestronglyMeasurable
        (hD k hk).1.aestronglyMeasurable
      simp only [Pi.mul_apply] at this
      rw [this]
      change (∫ ω, ((Z j ω:ℝ) - r j) ∂P) * (∫ ω, ((Z k ω:ℝ) - r k) ∂P) = 0
      rw [(hD j hj).2.1, zero_mul]
  have hsq : (fun ω => (∑ j ∈ s, D j ω)^2) = fun ω => ∑ j ∈ s, ∑ k ∈ s, D j ω * D k ω := by
    funext ω
    rw [sq, Finset.sum_mul_sum]
  have hint2 : Integrable (fun ω => ∑ j ∈ s, ∑ k ∈ s, D j ω * D k ω) P :=
    integrable_finsetSum _ fun j hj => integrable_finsetSum _ fun k hk => hmul j hj k hk
  refine ⟨integrable_finsetSum _ fun j hj => (hD j hj).1, ?_, ?_, ?_⟩
  · change Integrable (fun ω => (∑ j ∈ s, D j ω)^2) P
    rw [hsq]
    exact hint2
  · rw [integral_finsetSum _ fun j hj => (hD j hj).1]
    exact Finset.sum_eq_zero fun j hj => (hD j hj).2.1
  · change (∫ ω, (∑ j ∈ s, D j ω)^2 ∂P) = _
    rw [hsq, integral_finsetSum _ fun j hj => integrable_finsetSum _ fun k hk => hmul j hj k hk]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [integral_finsetSum _ fun k hk => hmul j hj k hk]
    rw [Finset.sum_congr rfl fun k hk => hval j hj k hk, Finset.sum_ite_eq s j]
    simp [hj]

end TetrominoDeposition.Ages.Noise
