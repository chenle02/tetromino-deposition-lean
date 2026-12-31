/-
Le Chen. T:exit-up. Uniform moment bounds by the two centres 0 and 1.
-/
module

public import TetrominoDeposition.Later.ExitUp.Steps.Mesh
public import TetrominoDeposition.Later.ExitUp.Steps.Squares

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Later.Crossover.Parts.Steps

open Graphical (Counts Time)
open Mix

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {W : Ω → Noise} {r : ℝ}

def speedBound (T : Time) : ℝ := 2 + 4 * coverBound 1 T

theorem moment_lip (h : CentredNoise (1 - r ^ 2) P N W) (hr : 0 ≤ r) (hr' : r ≤ 1)
    {s t T : Time} (hst : s ≤ t) (ht : t ≤ T) {c : ℝ} (hc : |c| ≤ 1) :
    |moment r P N W c t - moment r P N W c s| ≤ speedBound T * ((t : ℝ) - s) := by
  obtain ⟨δ,hδ,step⟩ := expand h hr hr' T 1 one_pos
  rw [mul_sub]
  refine mesh_compare (moment r P N W c) (fun x => speedBound T * x)
    hδ (fun u d hd hδd hu => ?_) hst ht
  have he := step u d hd hδd hu c hc
  have hj := jump_bound h hr hr' (le_trans (show u ≤ u+d from le_self_add) hu) hc
  have hJ : |1 - r ^ 2 + jump r P N W c u| ≤ 1 + 4 * coverBound 1 T := by
    refine (abs_add_le _ _).trans (add_le_add ?_ hj)
    rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hr hr'))]
    exact sub_le_self _ (sq_nonneg _)
  have a := (abs_sub_le (moment r P N W c (u+d) - moment r P N W c u)
    ((d : ℝ) * (1 - r ^ 2 + jump r P N W c u)) 0)
  rw [sub_zero, sub_zero, abs_mul, abs_of_nonneg d.coe_nonneg] at a
  simp only [NNReal.coe_add, speedBound]
  linarith only [a, he, mul_le_mul_of_nonneg_left hJ d.coe_nonneg]

/-- The unit shift recovers the mean. Both bounds have the same constant. -/
lemma moments_to_variance {v w x y A B : ℝ}
    (h₀ : |(w + y ^ 2) - (v + x ^ 2)| ≤ B)
    (h₁ : |(w + (y-1) ^ 2) - (v + (x-1) ^ 2)| ≤ B)
    (hx : |x| ≤ A) (hy : |y| ≤ A) :
    |y - x| ≤ (1 + 2 * A) * B ∧
    |(w + y ^ 2) - (v + x ^ 2)| ≤ (1 + 2 * A) * B ∧
    |w - v| ≤ (1 + 2 * A) * B := by
  have hm : |y - x| ≤ B := by
    rw [abs_le] at h₀ h₁ ⊢
    constructor <;> linarith only [h₀, h₁]
  have hA : 0 ≤ A := (abs_nonneg _).trans hx
  have hB : 0 ≤ B := (abs_nonneg _).trans h₀
  have le : B ≤ (1 + 2 * A) * B := le_mul_of_one_le_left hB (by linarith)
  refine ⟨hm.trans le, h₀.trans le, ?_⟩
  have hs : |(y+x)*(y-x)| ≤ (2*A)*B := by
    rw [abs_mul]
    exact mul_le_mul ((abs_add_le _ _).trans (by linarith)) hm (abs_nonneg _) (by positivity)
  rw [abs_le] at h₀ hs ⊢
  constructor <;> linarith only [h₀, hs]

theorem uniform : UniformMoments := by
  intro T
  have hA := bound_pos 0 T
  have hB := bound_pos 1 T
  refine ⟨(1 + 2 * coverBound 0 T) * speedBound T, by unfold speedBound; positivity, ?_⟩
  intro r hr hr' Ω _ P _ N W h s t hst ht
  have q₀ := moment_lip h hr hr' hst ht (c := 0) (by simp)
  have q₁ := moment_lip h hr hr' hst ht (c := 1) (by simp)
  have vals (u : Time) := flat_square h hr hr' 0 u
  have raw (u : Time) := square_shift (vals u) 0
  simp only [sub_zero] at raw
  unfold moment at q₀ q₁
  rw [square_shift (vals t), square_shift (vals s), sub_zero, sub_zero] at q₀
  rw [square_shift (vals t), square_shift (vals s)] at q₁
  dsimp only [flatVariance]
  rw [mul_assoc (1 + 2 * coverBound 0 T), raw t, raw s]
  exact moments_to_variance q₀ q₁ (mean_bound h hr hr' (hst.trans ht)) (mean_bound h hr hr' ht)

end TetrominoDeposition.Later.Crossover.Parts.Steps
