/-
Le Chen. The last fresh block reaches every column with probability at least one half. Book,
Chapter 7.
-/
module

public import TetrominoDeposition.Ring.AdvanceMean
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → ℕ → Letter L}

omit [IsProbabilityMeasure P] in
lemma avg_unfinished_step (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z)
    (z : ZMod L) (n : ℕ) :
    avg L μ (n+1) (unfinished z) ≤ avg L μ n (unfinished z) := by
  rw [avg_add h]
  refine avg_mono ha h ?_
  intro w _
  rw [avg_one h]
  have hu : (∫ _ : Letter L, unfinished z w ∂letterLaw L μ) = unfinished z w := by
    rw [integral_const,probReal_univ,one_smul]
  refine (integral_mono Integrable.of_finite Integrable.of_finite ?_).trans_eq hu
  intro a
  have hm := progress_mono z w [a]
  change unfinished z (w ++ [a]) ≤ unfinished z w
  unfold unfinished
  split_ifs <;> first | solve | norm_num | omega

omit [IsProbabilityMeasure P] in
/-- Each earlier rank had at least the final failure probability of
needing another step. Counting only successful steps bounds this sum. -/
lemma avg_unfinished (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z)
    (z : ZMod L) (n : ℕ) :
    (n : ℝ) * (interactionMass μ / L) * avg L μ n (unfinished z) ≤
      avg L μ n (fun w => (progress z w : ℝ)) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul,zero_mul]
    exact integral_nonneg fun _ => Nat.cast_nonneg _
  | succ n ih =>
    have hp : 0 ≤ interactionMass μ := measureReal_nonneg
    have hb := mul_le_mul_of_nonneg_left (avg_unfinished_step ha h z n)
      (show 0 ≤ ((n : ℝ)+1) * (interactionMass μ / L) by positivity)
    rw [Nat.cast_succ,avg_progress_step h]
    refine hb.trans ?_
    rw [add_mul,one_mul,add_mul]
    exact add_le_add ih le_rfl

def spreadLength (L : ℕ) (μ : Measure Mark) :=
  ⌈2 * (L : ℝ) * ((L : ℝ)-1) / interactionMass μ⌉₊

omit [IsProbabilityMeasure P] in
theorem half_failure (ha : Admissible L μ) (hp : 0 < interactionMass μ)
    (h : IID P (letterLaw L μ) Z) (z : ZMod L) :
    avg L μ (spreadLength L μ) (unfinished z) ≤ 1/2 := by
  let n := spreadLength L μ
  let p := interactionMass μ
  have hl : (1 : ℝ) < L := Nat.one_lt_cast.mpr (by have := ha.1; omega)
  have hl' : (0 : ℝ) < L := zero_lt_one.trans hl
  have hb : 2 * ((L : ℝ)-1) ≤ (n : ℝ) * (p/L) := by
    rw [← mul_div_assoc,le_div_iff₀ hl']
    have hc := (div_le_iff₀ hp).mp (Nat.le_ceil (2 * (L : ℝ) * ((L : ℝ)-1) / interactionMass μ))
    exact (show 2 * ((L : ℝ)-1) * L = 2 * L * ((L : ℝ)-1) by ring).trans_le hc
  have hu : avg L μ n (fun w => (progress z w : ℝ)) ≤ (L : ℝ) - 1 := by
    have he : (∫ _ : Fin n → Letter L, ((L : ℝ) - 1) ∂wordLaw L μ n) = (L : ℝ)-1 := by
      rw [integral_const,probReal_univ,one_smul]
    refine (integral_mono Integrable.of_finite Integrable.of_finite ?_).trans_eq he
    intro v
    have hi := Nat.cast_le (α := ℝ) |>.mpr (progress_le z (List.ofFn v))
    rwa [Nat.cast_sub (NeZero.pos L),Nat.cast_one] at hi
  have hz := (avg_unfinished ha h z n).trans hu
  apply (mul_le_mul_iff_right₀ (show 0 < (n : ℝ) * (p/L) by linarith)).mp
  change (n : ℝ) * (p/L) * avg L μ n (unfinished z) ≤ _
  exact hz.trans (by linarith)

end TetrominoDeposition.Ring
