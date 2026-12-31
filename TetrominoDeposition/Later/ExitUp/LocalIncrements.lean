/-
Le Chen. T:exit-up. A deterministic centre chosen at the left
endpoint makes the cost of changing the mean quadratic in the step.
-/
module

public import TetrominoDeposition.Later.ExitUp.Steps.Compact
import TetrominoDeposition.Mix.Frac.Noise

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Later.Crossover.Parts

open Graphical (Counts Time)
open Mix

namespace Steps

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {W : Ω → Noise}

lemma shift_jump {X M : Ω → ℝ} (hx : MemLp X 2 P) (hm : MemLp M 2 P) (c : ℝ) :
    (∫ ω, ((M ω - c) ^ 2 - (X ω - c) ^ 2) ∂P) =
    (∫ ω, M ω ^ 2 - X ω ^ 2 ∂P) - 2 * c * ∫ ω, M ω - X ω ∂P := by
  have m0 := square_shift hm 0
  have x0 := square_shift hx 0
  simp only [sub_zero] at m0 x0
  have im : Integrable (fun ω => (M ω - c) ^ 2) P :=
    (hm.sub (memLp_const c)).integrable_sq
  have ix : Integrable (fun ω => (X ω - c) ^ 2) P :=
    (hx.sub (memLp_const c)).integrable_sq
  rw [integral_sub im ix, integral_sub hm.integrable_sq hx.integrable_sq,
    integral_sub (hm.integrable one_le_two) (hx.integrable one_le_two),
    square_shift hm c, square_shift hx c, m0, x0]
  ring

lemma rate_eq (h : CentredNoise (1 - (0 : ℝ) ^ 2) P N W) (s : Time) :
    1 - (0 : ℝ) ^ 2 + jump 0 P N W (∫ ω, flat 0 N W 0 s ω ∂P) s = brownianRate P N W s := by
  have L (y : ℤ) := flat_square h le_rfl zero_le_one y s
  have top : MemLp (stepTop 0 N W 0 s) 2 P := raised_square (step_input h 0 s 0 L) 0
  unfold jump
  rw [shift_jump (L 0) top]
  simp [brownianRate, stepTop, ringed, add_sub_assoc]

lemma shift_cost {a b d C η : ℝ} (hd : 0 ≤ d) (hC : 0 < C)
    (h : |b-a| ≤ C*d) (hs : d ≤ η / 2 / C ^ 2) :
    (b-a)^2 ≤ η/2 * d := by
  calc
    _ = |b-a| ^ 2 := (sq_abs _).symm
    _ ≤ (C*d) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h _
    _ = (d * C^2) * d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity : 0 < C^2)).mp hs) hd

theorem at_brownian (h : BrownianClocks P N W) :
    VarianceExpansion (flatVariance 0 P N W) (brownianRate P N W) := by
  have h0 : CentredNoise (1 - (0 : ℝ) ^ 2) P N W := by
    simpa using (Frac.brownian_mix h).toCentredNoise
  refine ⟨?_, ?_⟩
  · unfold flatVariance
    rw [variance_congr (Y := fun _ => (0 : ℝ)) (flat_zero h0.toStickyNoise 0)]
    exact variance_zero P
  intro η hη
  obtain ⟨C,hC,lip⟩ := uniform exitWindow
  obtain ⟨δ,hδ,step⟩ := expand h0 le_rfl zero_le_one exitWindow
    (coverBound 0 exitWindow) (half_pos hη)
  refine ⟨min δ (η/2 / C^2), lt_min hδ (by positivity), fun s d hd hs ht => ?_⟩
  have le : s ≤ s+d := le_self_add
  have bound := (lip 0 le_rfl zero_le_one Ω P N W h0 s (s+d) le ht).1
  rw [NNReal.coe_add, add_sub_cancel_left] at bound
  have cost := shift_cost d.coe_nonneg hC bound (hs.trans (min_le_right _ _))
  have he := step s d hd (hs.trans (min_le_left _ _)) ht _
    (mean_bound h0 le_rfl zero_le_one (le.trans ht))
  unfold moment at he
  rw [rate_eq h0, square_shift (flat_square h0 le_rfl zero_le_one 0 (s+d)),
    square_shift (flat_square h0 le_rfl zero_le_one 0 s), sub_self, zero_pow two_ne_zero,
    add_zero] at he
  unfold flatVariance
  rw [abs_le] at he ⊢
  constructor
  · linarith only [he, cost]
  · linarith only [he, sq_nonneg ((∫ ω, flat 0 N W 0 (s+d) ω ∂P) -
      (∫ ω, flat 0 N W 0 s ω ∂P)), mul_nonneg hη.le d.coe_nonneg]

end Steps

/-- X2b of the split. -/
theorem localIncrements : LocalIncrements :=
  ⟨Steps.uniform, fun _ _ _ _ _ _ h => Steps.at_brownian h⟩

end TetrominoDeposition.Later.Crossover.Parts
