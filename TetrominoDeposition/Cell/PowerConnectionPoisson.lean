/-
Le Chen. A lower tail for the number of available side steps. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerConnectionTarget
public import TetrominoDeposition.Cell.ReachClosure
public import TetrominoDeposition.Cell.ConditionalGaps
public import TetrominoDeposition.Cell.ScoreMGF

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell.PowerConnection

open Graphical SpatialTest

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits} {a d : Time}

def rate : ℝ := 1 / 2 - Real.exp (-1)

lemma rate_pos : 0 < rate := by
  unfold rate
  rw [sub_pos, Real.exp_neg, ← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) Real.exp_one_gt_two

/-- Only a marginal count is needed. No conditional law at a random site is used. -/
lemma poisson_half {R : Ω → ℕ} {μ : Time} (law : HasLaw R (poissonMeasure μ) P) :
    P.real {ω | (R ω : ℝ) < (μ : ℝ) / 2} ≤ Real.exp (-(rate * μ)) := by
  let f : Ω → ℝ := fun ω => Real.exp (-1) ^ R ω
  have hm : AEStronglyMeasurable f P :=
    ((measurable_of_countable (fun k : ℕ => Real.exp (-1) ^ k)).comp_aemeasurable
      law.aemeasurable).aestronglyMeasurable
  have hf (ω) : 0 ≤ f ω := pow_nonneg (Real.exp_pos _).le _
  have hi : Integrable f P := by
    refine Integrable.of_bound hm 1 (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hf ω)]
    exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by norm_num))
  have he : (∫ ω, f ω ∂P) = Real.exp ((μ : ℝ) * (Real.exp (-1) - 1)) :=
    (law.integral_comp (measurable_of_countable
      (fun k : ℕ => Real.exp (-1) ^ k)).aestronglyMeasurable).trans (gap_generating _ _)
  let t := Real.exp (-((μ : ℝ) / 2))
  have ht : 0 < t := Real.exp_pos _
  have h : {ω | (R ω : ℝ) < (μ : ℝ) / 2} ⊆ {ω | t ≤ f ω} := by
    intro ω hω
    change Real.exp _ ≤ Real.exp (-1) ^ R ω
    rw [← Real.exp_natCast_mul, Real.exp_le_exp]
    change (R ω : ℝ) < (μ : ℝ) / 2 at hω
    linarith
  apply le_of_mul_le_mul_left _ ht
  refine (mul_le_mul_of_nonneg_left (measureReal_mono h) ht.le).trans
    ((mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hf) hi t).trans ?_)
  unfold t rate
  rw [he, ← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

lemma short_arm (hα : 0 < (α : ℝ)) (hc : MarkedClocks α P N M) (had : a ≤ d)
    (z : ℤ) (b : Bool) :
    P.real {ω | (outward b (N ω) (M ω) a d z : ℝ) < (α : ℝ) * ((d : ℝ) - a) / 2} ≤
      Real.exp (-(rate * ((α : ℝ) * ((d : ℝ) - a)))) := by
  have law := ((cellReach.2 α hα Ω P N M hc).1 a d had z b).1
  have e : ((fraction α * (d - a) : Time) : ℝ) = (α : ℝ) * ((d : ℝ) - a) := by
    rw [NNReal.coe_mul, NNReal.coe_sub had]
    rfl
  rw [← e]
  exact poisson_half law

end TetrominoDeposition.Cell.PowerConnection
