/-
Le Chen. Convergence in mean from the lower bound and the means. Book, Chapter 4.
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace TetrominoDeposition.Ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ι : Type*} [Preorder ι] {Y : ι → Ω → ℝ} {v : ℝ}

/-- The deficits are bounded by the candidate speed. The bound on the means
controls the absolute errors by twice the expected deficits. -/
lemma mean_limit [(atTop : Filter ι).IsCountablyGenerated]
    (hv : 0 ≤ v) (hi : ∀ n, Integrable (Y n) P)
    (hn : ∀ᵐ ω ∂P, ∀ n, 0 ≤ Y n ω)
    (hb : ∀ n, (∫ ω, Y n ω ∂P) ≤ v)
    (ht : ∀ᵐ ω ∂P, ∀ b : ℝ, b < v → ∀ᶠ n in atTop, b < Y n ω) :
    Tendsto (fun n => ∫ ω, |Y n ω - v| ∂P) atTop (𝓝 0) := by
  let D (n : ι) (ω : Ω) := max (v - Y n ω) 0
  have hD (n : ι) : Integrable (D n) P := by
    have h : Integrable (fun ω => v - Y n ω) P := (integrable_const v).sub (hi n)
    exact h.pos_part
  have hbound (n : ι) : ∀ᵐ ω ∂P, ‖D n ω‖ ≤ v := by
    filter_upwards [hn] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ D n ω from le_max_right _ _)]
    exact max_le (sub_le_self _ (hω n)) hv
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => D n ω) atTop (𝓝 0) := by
    filter_upwards [ht] with ω hω
    refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall fun _ =>
      h.trans_le (le_max_right _ _), ?_⟩
    intro ε hε
    filter_upwards [hω (v - ε) (sub_lt_self _ hε)] with n h
    exact max_lt_iff.mpr ⟨sub_lt_comm.mp h, hε⟩
  have hzero := tendsto_integral_filter_of_dominated_convergence (F := D)
    (f := fun _ => (0 : ℝ)) (l := atTop) (μ := P) (fun _ => v)
    (Eventually.of_forall fun n => (hD n).aestronglyMeasurable)
    (Eventually.of_forall hbound) (integrable_const v) hlim
  rw [integral_zero] at hzero
  have htwo := hzero.const_mul 2
  rw [mul_zero] at htwo
  refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun n => ?_) htwo
  have heq (x : ℝ) : |x - v| = (x - v) + 2 * max (v - x) 0 := by
    rcases le_total x v with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), mul_zero, add_zero]
  simp only [heq]
  have hs : Integrable (fun ω => Y n ω - v) P := (hi n).sub (integrable_const v)
  change (∫ ω, (Y n ω - v) + 2 * D n ω ∂P) ≤ 2 * ∫ ω, D n ω ∂P
  rw [integral_add hs ((hD n).const_mul 2), integral_sub (hi n) (integrable_const v),
    integral_const, probReal_univ, one_smul, integral_const_mul]
  exact add_le_of_nonpos_left (sub_nonpos.mpr (hb n))

lemma mean_of_l1 (hi : ∀ n, Integrable (Y n) P)
    (ht : Tendsto (fun n => ∫ ω, |Y n ω - v| ∂P) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, Y n ω ∂P) atTop (𝓝 v) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) ht
  have h := abs_integral_le_integral_abs (μ := P) (f := fun ω => Y n ω - v)
  rw [integral_sub (hi n) (integrable_const v), integral_const, probReal_univ, one_smul] at h
  rw [Real.dist_eq]
  exact h

end TetrominoDeposition.Ring
