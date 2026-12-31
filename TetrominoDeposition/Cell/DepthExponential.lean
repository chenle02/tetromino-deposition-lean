/-
Le Chen. Book, Chapters 4 and 16. Uses the companion's graphical search and clock APIs.
-/
module

public import TetrominoDeposition.Cell.DepthAtom
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {e : Ω → ℕ → Prop} {D : Ω → ℕ} {a : ℝ}

lemma discrete_exponential (μ : Measure ℕ) [IsFiniteMeasure μ] (θ : ℝ)
    (hb : ∀ k : ℕ, μ.real {k} ≤ a^k / k.factorial) :
    Integrable (fun k : ℕ => Real.exp (θ * k)) μ ∧
    (∫ k : ℕ, Real.exp (θ * k) ∂μ) ≤ Real.exp (Real.exp θ * a) := by
  let f (k : ℕ) := Real.exp (θ * k)
  have hs : Summable (fun k : ℕ => μ.real {k} * f k) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg measureReal_nonneg (Real.exp_pos _).le)
      (exponential_atom μ θ hb) (Real.summable_pow_div_factorial _)
  have hi : Integrable f μ := by
    rw [← Measure.sum_smul_dirac μ]
    refine integrable_sum_dirac (fun k => measure_ne_top _ _) ?_
    simpa only [measureReal_def,f,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using hs
  refine ⟨hi,?_⟩
  rw [integral_countable hi]
  simp only [smul_eq_mul]
  apply (hs.tsum_le_tsum (exponential_atom μ θ hb)
    (Real.summable_pow_div_factorial _)).trans
  exact le_of_eq (by rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div])

lemma depth_exponential (hm : AEMeasurable D P)
    (hb : ∀ k : ℕ, (P.map D).real {k} ≤ a^k / k.factorial) (θ : ℝ) :
    Integrable (fun ω => Real.exp (θ * D ω)) P ∧
    (∫ ω, Real.exp (θ * D ω) ∂P) ≤ Real.exp (Real.exp θ * a) := by
  obtain ⟨hi,hle⟩ := discrete_exponential (P.map D) θ hb
  rw [integral_map hm hi.aestronglyMeasurable] at hle
  exact ⟨(integrable_map_measure hi.aestronglyMeasurable hm).mp hi,hle⟩

end TetrominoDeposition.Cell
