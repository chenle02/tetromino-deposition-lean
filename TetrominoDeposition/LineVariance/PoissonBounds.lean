/-
Le Chen. T:line-variance. Average the fixed-count variance, then bound the variance of the
mean as a function of the Poisson count. Book, Chapter 12.
-/
module

public import TetrominoDeposition.LineVariance.PoissonUpperTarget
public import TetrominoDeposition.LineVariance.ReverseMean
public import TetrominoDeposition.LineVariance.InsertionBounds.Data
public import TetrominoDeposition.Ring.GainBounds
public import TetrominoDeposition.Ring.FunctionVariance

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.LineVariance.B5

open Graphical TetrominoDeposition.Ring

variable {L : ℕ} [NeZero L] (μ : Measure Mark) [IsProbabilityMeasure μ]

/-- The linear envelope is integrable and averages exactly to 239440 t. -/
lemma conditional_variance (hv : CountVarianceUpper) (hL : 9 ≤ L) (t : Time) :
    Integrable (countVariance L μ) (poissonMeasure (L * t)) ∧
    (∫ n, countVariance L μ n ∂poissonMeasure (L * t)) ≤ 239440 * (t : ℝ) := by
  have hn : HasLaw id (poissonMeasure (L * t)) (poissonMeasure (L * t)) := HasLaw.id
  have hi : Integrable (fun n : ℕ => (n : ℝ)) (poissonMeasure (L * t)) :=
    (poisson_memLp measurable_id hn).integrable one_le_two
  have hb : Integrable (fun n : ℕ => 239440 * (n : ℝ) / L) (poissonMeasure (L * t)) :=
    (hi.const_mul 239440).div_const (L : ℝ)
  have hc : Integrable (countVariance L μ) (poissonMeasure (L * t)) := by
    refine hb.mono' (measurable_of_countable _).aestronglyMeasurable ?_
    filter_upwards with n
    have h0 : 0 ≤ countVariance L μ n := variance_nonneg _ _
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact hv L hL μ n
  refine ⟨hc, (integral_mono hc hb (hv L hL μ)).trans_eq ?_⟩
  have hm : (∫ n : ℕ, (n : ℝ) ∂poissonMeasure (L * t)) = ((L * t : Time) : ℝ) :=
    poisson_mean measurable_id hn
  rw [integral_div, integral_const_mul, hm, NNReal.coe_mul, NNReal.coe_natCast]
  have hl : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  field_simp

/-- The lower step required by Ring.cost_variance follows from the
at-least-one unit of total height gained at each launch. -/
lemma mean_steps (hs : CountMeanStep) (hL : 9 ≤ L) (n : ℕ) :
    1 / (L : ℝ) ≤ expectedHeight L μ (n + 1) - expectedHeight L μ n ∧
    expectedHeight L μ (n + 1) - expectedHeight L μ n ≤ 1380 / (L : ℝ) := by
  have ha := B2.admissible μ hL
  have hi := ReverseWord.iid L μ
  refine ⟨?_, (abs_le.mp (hs L hL μ n)).2⟩
  have hl : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  rw [div_le_iff₀ hl, mul_comm, ← increment_eq_expectedHeight ha hi]
  exact (increment_bounds ha hi n).1

/-- Apply the two-copy count estimate with the identity on the Poisson space. -/
lemma mean_variance (hs : CountMeanStep) (hL : 9 ≤ L) (t : Time) :
    MemLp (expectedHeight L μ) 2 (poissonMeasure (L * t)) ∧
    variance (expectedHeight L μ) (poissonMeasure (L * t)) ≤ 1380^2 * (t : ℝ) / L := by
  have hn : HasLaw id (poissonMeasure (L * t)) (poissonMeasure (L * t)) := HasLaw.id
  obtain ⟨hm, _, hv⟩ := cost_variance (by norm_num : (0 : ℝ) < 1380)
    (mean_steps μ hs hL) t id measurable_id hn
  exact ⟨hm, hv⟩

lemma ring_bound (hv : CountVarianceUpper) (hs : CountMeanStep) : PoissonUpper := by
  intro L _ hL μ _ t Q
  obtain ⟨hi, hc⟩ := conditional_variance μ hv hL t
  obtain ⟨hm, hb⟩ := mean_variance μ hs hL t
  exact ⟨hi, hm, hc, hb, add_le_add hc hb⟩

end TetrominoDeposition.LineVariance.B5
