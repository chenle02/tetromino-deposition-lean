/-
Le Chen. Second moment of the half range at an arbitrary launch count. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.Extremes
public import TetrominoDeposition.Ring.ProgressBound
public import TetrominoDeposition.Ring.SpreadAlgebra
public import TetrominoDeposition.Ring.BlockMoment

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → ℕ → Letter L}

/-- The old range contributes only when the chosen maximizer fails to reach
all columns. The square of the failure indicator is the indicator itself. -/
private lemma range_sq_step (f : Surface L) (z : ZMod L) (hz : peak f = f z)
    {w : List (Letter L)} (hw : Fits w) :
    halfRange (run w f)^2 ≤ (1 + 71/29) * (peak (run w 0) / 2)^2 +
      ((1 + 29/71) * halfRange f^2) * unfinished z w := by
  have hs : halfRange (run w f) ≤ peak (run w 0) / 2 + halfRange f * unfinished z w := by
    by_cases hu : progress z w < L-1
    · rw [unfinished, ite_eq_left hu, mul_one]
      exact halfRange_step hw f
    · rw [unfinished, ite_eq_right hu, mul_zero, add_zero]
      exact halfRange_success hw f (hz.trans_le (carried_all hw z f (le_of_not_gt hu)))
  have hu : unfinished z w ^ 2 = unfinished z w := by
    unfold unfinished
    split <;> norm_num
  refine (pow_le_pow_left₀ (halfRange_nonneg _) hs 2).trans ((spread_add_sq _ _).trans_eq ?_)
  rw [mul_pow, hu, mul_assoc (1 + 29/71 : ℝ)]

/-- First hold the entire prefix fixed. Its maximizing column can be chosen
before taking the average over the independent final block. -/
private lemma range_full (ha : Admissible L μ) (hp : 0 < interactionMass μ)
    (h : IID P (letterLaw L μ) Z) (f : Surface L) :
    avg L μ (spreadLength L μ) (fun w => halfRange (run w f)^2) ≤
      (1 + 71/29) * (290 * ((L : ℝ) / interactionMass μ))^2 +
        ((1 + 29/71) / 2) * halfRange f^2 := by
  obtain ⟨z,hz⟩ := peak_attained f
  let m := spreadLength L μ
  let u := (L : ℝ) / interactionMass μ
  calc
    _ ≤ avg L μ m (fun w => (1 + 71/29) * (peak (run w 0) / 2)^2 +
          ((1 + 29/71) * halfRange f^2) * unfinished z w) :=
      avg_mono ha h fun _ hw => range_sq_step f z hz hw
    _ = (1 + 71/29) * avg L μ m (fun w => (peak (run w 0) / 2)^2) +
          ((1 + 29/71) * halfRange f^2) * avg L μ m (unfinished z) := by
      unfold avg
      rw [integral_add Integrable.of_finite Integrable.of_finite,
        integral_const_mul, integral_const_mul]
    _ ≤ (1 + 71/29) * (290 * u)^2 + ((1 + 29/71) * halfRange f^2) * (1/2) :=
      add_le_add (mul_le_mul_of_nonneg_left (block_moment ha hp h le_rfl) (by norm_num))
        (mul_le_mul_of_nonneg_left (half_failure ha hp h z)
          (mul_nonneg (by norm_num) (sq_nonneg _)))
    _ = _ := by unfold u; ring

theorem count_range (ha : Admissible L μ) (hp : 0 < interactionMass μ)
    (h : IID P (letterLaw L μ) Z) (n : ℕ) :
    avg L μ n (fun w => halfRange (run w 0)^2) ≤ rangeBound L μ := by
  let m := spreadLength L μ
  let u := (L : ℝ) / interactionMass μ
  have hm : 0 < m := by
    have hl : (1 : ℝ) < L := Nat.one_lt_cast.mpr (by have := ha.1; omega)
    unfold m spreadLength
    exact Nat.ceil_pos.mpr (div_pos (mul_pos
      (mul_pos (by norm_num : (0 : ℝ) < 2) (zero_lt_one.trans hl)) (sub_pos.mpr hl)) hp)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ m
    · have hmin {w : List (Letter L)} (hw : Fits w) :
          peak (0 : Surface L) ≤ low (run w 0) := by
        obtain ⟨z,hz⟩ := peak_attained (0 : Surface L)
        exact Finset.le_inf' _ _ fun x _ => hz.trans_le (run_grows hw 0 x)
      calc
        _ ≤ avg L μ n (fun w => (peak (run w 0) / 2)^2) :=
          avg_mono ha h fun _ hw => pow_le_pow_left₀ (halfRange_nonneg _)
            (halfRange_success hw 0 (hmin hw)) 2
        _ ≤ (290 * u)^2 := block_moment ha hp h hn
        _ = 290^2 * u^2 := mul_pow _ _ _
        _ ≤ rangeBound L μ :=
          mul_le_mul_of_nonneg_right (by norm_num : (290 : ℝ)^2 ≤ 10^6) (sq_nonneg u)
    let r := n - m
    have hr : r < n := by omega
    have he : n = r + m := by omega
    rw [he, avg_add h]
    simp_rw [run_append]
    calc
      _ ≤ avg L μ r (fun w => (1 + 71/29) * (290 * u)^2 +
            ((1 + 29/71) / 2) * halfRange (run w 0)^2) :=
        avg_mono ha h fun w _ => range_full ha hp h (run w 0)
      _ = (1 + 71/29) * (290 * u)^2 + ((1 + 29/71) / 2) *
            avg L μ r (fun w => halfRange (run w 0)^2) := by
        unfold avg
        rw [integral_add Integrable.of_finite Integrable.of_finite,
          integral_const, probReal_univ, one_smul, integral_const_mul]
      _ ≤ (1 + 71/29) * (290 * u)^2 + ((1 + 29/71) / 2) * rangeBound L μ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih r hr) (by norm_num))
      _ = (1 + 71/29) * (290 * u)^2 + (1 + 29/71) * (1000 * u)^2 / 2 := by
        unfold rangeBound u
        ring
      _ ≤ rangeBound L μ := spread_step_bound u

end TetrominoDeposition.Ring
