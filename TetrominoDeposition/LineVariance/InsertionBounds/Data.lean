/-
Le Chen. T:line-variance. Catalogue checks, jar constants and fixed-count averages on the
ring. See Chapter 12.
-/
module

public import TetrominoDeposition.LineVariance.InsertionBoundsTarget
public import TetrominoDeposition.Ring.ResetRow
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.UniformOn
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.LineVariance.B2

open Graphical TetrominoDeposition.Ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma sizes : ∀ g : Mark, 1 ≤ Landing.width g ∧ Landing.width g ≤ 4 ∧
    (piece g.1).card ≤ 4 ∧ (footprint g).card = Landing.width g := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma reader_range : ∀ g : Mark, ∀ c ∈ readers g, -1 ≤ c ∧ c ≤ (Landing.width g : ℤ) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma vertical_row : ∀ g : Mark, ¬ Cell.interacting g →
    footprint g = {0} ∧ readers g = {0} ∧ weight g 0 0 = ((piece g.1).card : ℤ) := by
  unfold Cell.interacting
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma adjacent : ∀ g : Mark, Cell.interacting g → ∀ i ∈ footprint g,
    ∃ c ∈ readers g, (c = i + 1 ∨ c + 1 = i) ∧ 0 ≤ weight g i c := by
  unfold Cell.interacting
  decide

open scoped Classical

variable {L : ℕ}

lemma width_lt (hL : 9 ≤ L) (g : Mark) : Landing.width g < L :=
  lt_of_le_of_lt (sizes g).2.1 (by omega)

lemma fits (hL : 9 ≤ L) (v : List (Letter L)) : Fits v :=
  fun a _ => width_lt hL a.2

lemma area_le (g : Mark) : ((piece g.1).card : ℝ) ≤ 4 := by
  exact_mod_cast (sizes g).2.2.1

lemma jarBounds : JarBounds := by
  intro μ hμ
  have hp : (∫ g, if Cell.interacting g then (1 : ℝ) else 0 ∂μ) = interactionMass μ := by
    simpa only [interactionMass, Set.indicator, Set.mem_ofPred_eq, smul_eq_mul, mul_one]
      using integral_indicator_const (μ := μ) (1 : ℝ)
        (Set.toFinite {g : Mark | Cell.interacting g}).measurableSet
  refine ⟨measureReal_nonneg, measureReal_le_one, ?_, ?_, ?_, ?_⟩
  · apply integral_nonneg
    intro g
    simp only [Pi.zero_apply]
    split <;> simp
  · refine le_trans (b := ∫ _g, (4 : ℝ) ∂μ) ?_ ?_
    · apply integral_mono Integrable.of_finite Integrable.of_finite
      intro g
      simp only
      split
      · norm_num
      · exact area_le g
    · rw [integral_const, probReal_univ, one_smul]
  · rw [← hp]
    apply integral_mono Integrable.of_finite Integrable.of_finite
    intro g
    simp only
    split
    · exact_mod_cast (sizes g).1
    · exact le_rfl
  · rw [← hp, ← integral_const_mul]
    apply integral_mono Integrable.of_finite Integrable.of_finite
    intro g
    simp only
    split
    · rw [mul_one]
      exact_mod_cast (sizes g).2.1
    · rw [mul_zero]

variable [NeZero L] (μ : Measure Mark) [IsProbabilityMeasure μ]

omit [NeZero L] [IsProbabilityMeasure μ] in
lemma admissible (hL : 9 ≤ L) : Admissible L μ :=
  ⟨by omega, fun g _ => width_lt hL g⟩

lemma stream (L : ℕ) [NeZero L] :
    IID (Measure.infinitePi fun _ : ℕ => letterLaw L μ) (letterLaw L μ) id :=
  ⟨measurable_id, iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id),
    fun k => (measurePreserving_eval_infinitePi (fun _ : ℕ => letterLaw L μ) k).hasLaw⟩

/-- Average an observable over only the prefix. -/
def mean (L : ℕ) [NeZero L] (μ : Measure Mark) (j : ℕ) (f : Surface L → ℝ) : ℝ :=
  ∫ u, f (run (List.ofFn u) 0) ∂wordLaw L μ j

lemma mean_column (hL : 9 ≤ L) (j : ℕ) (x : ZMod L) :
    mean L μ j (fun h => h x) = expectedHeight L μ j :=
  (prefix_integral (stream μ L) j (fun h => h x)).symm.trans
    (column_expectation (admissible μ hL) (stream μ L) j x)

lemma mean_bond (hL : 9 ≤ L) (j : ℕ) (x : ZMod L) :
    mean L μ j (fun h => |h (x+1) - h x|) = countSlope L μ j := by
  have ha := admissible μ hL
  have hr := (statistics_fixed (wordDynamics ha.1) ha (stream μ L) j).2.1 x
  have hm : Measurable (fun h : Surface L => |h 1 - h 0|) :=
    continuous_abs.measurable.comp ((measurable_pi_apply 1).sub (measurable_pi_apply 0))
  have hd := hr.comp hm
  simp only [comp_def, rotate, zero_add, add_comm 1 x] at hd
  exact (prefix_integral (stream μ L) j (fun h => |h (x+1) - h x|)).symm.trans
    (hd.integral_eq.trans (prefix_integral (stream μ L) j (fun h => |h 1 - h 0|)))

/-- Restore the sum over anchors by cancelling the uniform factor. -/
lemma letter_sum (f : Letter L → ℝ) :
    (L : ℝ) * (∫ a, f a ∂letterLaw L μ) = ∫ g, ∑ x, f (x,g) ∂μ := by
  rw [letterLaw, integral_prod_symm _ Integrable.of_finite, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  have hn : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  simp only
  rw [integral_fintype Integrable.of_finite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [measureReal_def, uniformOn_univ, Measure.count_singleton, ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_natCast, ZMod.card, smul_eq_mul, one_div_mul_eq_div,
    mul_div_cancel₀ _ hn]

end TetrominoDeposition.LineVariance.B2
