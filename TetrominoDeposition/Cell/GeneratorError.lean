/-
Le Chen. Centred exponential moments and tails at a fixed sticky fraction. Book, Chapters 4
and 14. Time and tilt are physical throughout.
-/
module

public import TetrominoDeposition.Cell.ReadGrowth

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {A : Finset ℤ} {F : Profile ℝ → ℝ} {u U θ D a t r : ℝ} {z : ℤ}

lemma error_slope_le (h : MarkedClocks α P N B) (ha : 0 < (α:ℝ))
    (hf : LocalRead A F) (hu : |u| ≤ U)
    (hθ : |θ| * gainBound α U ≤ 1/2) (t : ℝ) :
    let a := 1 + gainBound α U * θ
    let m := readMean P N B u
    localGenerator α u A (fun G => m G t) (expRead θ F) -
      Real.exp (θ * m F (a*t)) *
        (θ * (localGenerator α u A (fun G => m G (a*t)) F * a)) ≤
      localGenerator α u A (fun G => readError P N B u θ a G t) F := by
  intro a m
  simp only [localGenerator,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  obtain ⟨h₀,h₁⟩ := mean_gain hf h ha u p (a*t)
  have hb := launch_exp_gain (x:=m F (a*t)) h₀
    (show m (F ∘ siteLaunch u p) (a*t) - m F (a*t) ≤ gainBound α U from
      h₁.trans (by unfold gainBound; gcongr)) hθ
  rw [add_sub_cancel] at hb
  change (intensity α p.2:ℝ) * (m (expRead θ (F ∘ siteLaunch u p)) t -
    m (expRead θ F) t) - _ ≤ (intensity α p.2:ℝ) *
      ((m (expRead θ (F ∘ siteLaunch u p)) t - Real.exp (θ * m (F ∘ siteLaunch u p) (a*t))) -
        (m (expRead θ F) t - Real.exp (θ * m F (a*t))))
  change _ ≤ Real.exp (θ * m F (a*t)) * (θ * ((m (F ∘ siteLaunch u p) (a*t) -
    m F (a*t)) * a)) at hb
  linarith only [mul_le_mul_of_nonneg_left hb (intensity α p.2).coe_nonneg]

end TetrominoDeposition.Cell
