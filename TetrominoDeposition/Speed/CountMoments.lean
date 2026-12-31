/-
Le Chen. Second moments used in the window estimate: Poisson counts, search depths with
exponential moments, and products of two square-integrable variables. (M4d′).
-/
module

public import TetrominoDeposition.Cell.SizeBias
public import TetrominoDeposition.Cell.DepthTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace TetrominoDeposition.Speed

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A Poisson variable has a finite second moment. -/
lemma poisson_sq {X : Ω → ℕ} {r : Time} (h : HasLaw X (poissonMeasure r) P) :
    Integrable (fun ω => ((X ω : ℝ))^2) P := by
  have hm := ((measurable_of_countable (fun k : ℕ => ((k : ℝ))^2)).comp_aemeasurable
    h.aemeasurable).aestronglyMeasurable
  refine ⟨hm, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have e := size_shift r (fun k => (k : ℝ≥0∞))
  have f := lintegral_map' (measurable_of_countable
    (fun k : ℕ => (k : ℝ≥0∞) * k)).aemeasurable h.aemeasurable
  rw [h.map_eq, e] at f
  have g : ∫⁻ k, ((k + 1 : ℕ) : ℝ≥0∞) ∂poissonMeasure r < ∞ := by
    have e1 := size_shift r (fun _ => 1)
    simp only [mul_one, lintegral_const, measure_univ] at e1
    simp only [Nat.cast_add, Nat.cast_one]
    rw [lintegral_add_right _ measurable_const, e1]
    simp
  calc (∫⁻ ω, ENNReal.ofReal ‖((X ω : ℝ))^2‖ ∂P)
      = ∫⁻ ω, (X ω : ℝ≥0∞) * X ω ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ < ∞ := by
        rw [← f]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top g

/-- A search depth has a finite second moment. -/
lemma depth_sq {e : Ω → ℕ → Prop} {a : ℝ} (h : DepthLaw P e a) :
    Integrable (fun ω => ((extent (e ω) : ℝ))^2) P := by
  obtain ⟨-, hm, -, -, hexp⟩ := h
  refine (((hexp 1).1).const_mul 2).mono'
    (((measurable_of_countable (fun k : ℕ => ((k : ℝ))^2)).comp_aemeasurable
      hm).aestronglyMeasurable) (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), one_mul]
  have hx : (0 : ℝ) ≤ (extent (e ω) : ℝ) := Nat.cast_nonneg _
  have := Real.quadratic_le_exp_of_nonneg hx
  nlinarith

/-- The product of two square-integrable variables is integrable. -/
lemma mul_of_sq {f g : Ω → ℝ} (hf : AEStronglyMeasurable f P) (hg : AEStronglyMeasurable g P)
    (hf2 : Integrable (fun ω => f ω ^ 2) P) (hg2 : Integrable (fun ω => g ω ^ 2) P) :
    Integrable (fun ω => f ω * g ω) P := by
  refine (hf2.add hg2).mono' (hf.mul hg) (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul, Pi.add_apply]
  nlinarith [sq_nonneg (|f ω| - |g ω|), sq_abs (f ω), sq_abs (g ω)]

end TetrominoDeposition.Speed
