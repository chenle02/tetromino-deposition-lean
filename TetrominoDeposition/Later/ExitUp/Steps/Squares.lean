/-
Le Chen. T:exit-up. An expansion for squares about deterministic centres.
The step input and square model are those of L:exit-band.
-/
module

public import TetrominoDeposition.Later.ExitUp.SplitTarget
public import TetrominoDeposition.Mix.BandClose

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

def moment (r : ℝ) (P : Measure Ω) (N : Ω → Counts) (W : Ω → Noise) (c : ℝ) (s : Time) :=
  ∫ ω, (flat r N W 0 s ω - c) ^ 2 ∂P

def jump (r : ℝ) (P : Measure Ω) (N : Ω → Counts) (W : Ω → Noise) (c : ℝ) (s : Time) :=
  ∫ ω, ((stepTop r N W 0 s ω - c) ^ 2 - (flat r N W 0 s ω - c) ^ 2) ∂P

lemma bound_pos (C : ℝ) (T : Time) : 0 < coverBound C T := by
  unfold coverBound momentBound
  positivity

lemma mean_bound (h : CentredNoise (1 - r ^ 2) P N W) (hr : 0 ≤ r) (hr' : r ≤ 1)
    {s T : Time} (hs : s ≤ T) :
    |∫ ω, flat r N W 0 s ω ∂P| ≤ coverBound 0 T := by
  refine le_trans (abs_integral_cover h hr hr' 0 le_rfl hs zero_le_one
    (C := 0) ?_) (one_mul _).le
  intro ω
  simpa only [one_mul, sub_zero] using
    (cover_bounds (N := N) (W := W) hr hr' (abs_zero.le : |(0 : ℝ)| ≤ 0) 0 s s ω).1

lemma jump_bound (h : CentredNoise (1 - r ^ 2) P N W) (hr : 0 ≤ r) (hr' : r ≤ 1)
    {s T : Time} (hs : s ≤ T) {c C : ℝ} (hc : |c| ≤ C) :
    |jump r P N W c s| ≤ 4 * coverBound C T := by
  obtain ⟨hi, hb⟩ := cover_exp h hr hr' C 0 le_rfl hs
  unfold jump
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.const_mul 4) (ae_of_all _ fun ω => ?_)).trans ?_
  · rw [Real.norm_eq_abs]
    obtain ⟨-, -, ha, hx, -⟩ := cover_bounds (N := N) (W := W) hr hr' hc 0 s s ω
    have ht := (le_add_of_nonneg_right (abs_nonneg _)).trans ha
    have aux (y : ℝ) (hy : |y| ≤ cover r N W C 0 s s ω) :
        y ^ 2 ≤ 2 * Real.exp (3 * cover r N W C 0 s s ω) := by
      rw [← sq_abs]
      exact (exp_square (abs_nonneg y)).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith [abs_nonneg y])) zero_le_two)
    have u := aux _ ht
    have v := aux _ hx
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (sq_nonneg _)]; linarith)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb (by norm_num)

/-- The linear term is the noise variance rate plus the square change at a ring. -/
theorem expand (h : CentredNoise (1 - r ^ 2) P N W) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (T : Time) (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s d : Time, 0 < d → (d : ℝ) ≤ δ → s + d ≤ T →
      ∀ c : ℝ, |c| ≤ C →
        |moment r P N W c (s+d) - moment r P N W c s -
          (d : ℝ) * (1 - r ^ 2 + jump r P N W c s)| ≤ η * d := by
  obtain ⟨δ, hδ, step⟩ := step_square h hr hr' T C (half_pos hη)
  have hp : 0 < 4 * coverBound C T := mul_pos (by norm_num) (bound_pos _ _)
  refine ⟨min δ (η/2 / (4 * coverBound C T)), lt_min hδ (div_pos (half_pos hη) hp),
    fun s d hd hdδ ht c hc => ?_⟩
  obtain ⟨hd₁, hd₂⟩ := le_min_iff.mp hdδ
  have err := (step d hd hd₁ s ht 0 c hc).2
  have st := step_input h 0 s d (fun y => flat_square h hr hr' y s)
  have eq := (model_square st r c).2
  change (∫ ω, (stepModel r N W 0 s (s+d) ω - c) ^ 2 ∂P) =
    moment r P N W c s + (1 - r ^ 2) * d +
      (1 - Real.exp (-(d : ℝ))) * jump r P N W c s at eq
  rw [eq] at err
  have hb := jump_bound h hr hr' (le_trans (show s ≤ s+d from le_self_add) ht) hc
  obtain ⟨lo, hi, -⟩ := ring_chance d
  have residual : |(1 - Real.exp (-(d : ℝ)) - d) * jump r P N W c s| ≤ η/2 * d := by
    rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hi)]
    calc
      _ ≤ (d : ℝ) ^ 2 * (4 * coverBound C T) :=
        mul_le_mul (by linarith) hb (abs_nonneg _) (sq_nonneg _)
      _ = (d * (4 * coverBound C T)) * d := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_div_iff₀ hp).mp hd₂) d.coe_nonneg
  rw [show moment r P N W c (s+d) - moment r P N W c s -
      (d : ℝ) * (1 - r ^ 2 + jump r P N W c s) =
      (moment r P N W c (s+d) - (moment r P N W c s + (1 - r ^ 2) * d +
        (1 - Real.exp (-(d : ℝ))) * jump r P N W c s)) +
        (1 - Real.exp (-(d : ℝ)) - d) * jump r P N W c s by ring]
  exact (abs_add_le _ _).trans ((add_le_add err residual).trans_eq (by ring))

end TetrominoDeposition.Later.Crossover.Parts.Steps
