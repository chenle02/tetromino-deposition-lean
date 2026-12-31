/-
Le Chen. Integer prices and moments of flat spatial differences. Book, Chapters 13 and 15. For the
underlying price comparison, Chapter 13 credits the Hexagon preprint contributed by Scott
Armstrong.
-/
module

public import TetrominoDeposition.Cell.PriceMomentsTarget
public import Mathlib.Analysis.Convex.Mul

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {n : Counts} {y : ℤ} {t : Time} {B : Bits} {k : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

lemma curvature_nonneg (hk : Even k) (a : ℤ) : 0 ≤ curvature k a := by
  have hc : ConvexOn ℝ univ (fun x : ℝ => x^k) := hk.convexOn_pow
  have h := hc.2 (show (a:ℝ)+1 ∈ univ from mem_univ _)
    (show (a:ℝ)-1 ∈ univ from mem_univ _) (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (1/2:ℝ)*((a:ℝ)+1) + 1/2*((a:ℝ)-1) = (a:ℝ) by ring] at h
  unfold curvature
  linarith

lemma curvature_succ (m : ℕ) (a : ℤ) :
    curvature (m+1) a = (a:ℝ)*curvature m a + (((a:ℝ)+1)^m-((a:ℝ)-1)^m) := by
  unfold curvature
  simp only [pow_succ]
  ring

lemma power_span (m : ℕ) (a : ℝ) :
    |(a+1)^m - (a-1)^m| ≤ 2*(m:ℝ)*(1+|a|)^(m-1) := by
  have h₁ : max |a+1| |a-1| ≤ 1+|a| := by
    rw [add_comm 1 |a|]
    exact max_le ((abs_add_le a 1).trans (by rw [abs_one]))
      ((abs_sub a 1).trans (by rw [abs_one]))
  refine (abs_pow_sub_pow_le (a+1) (a-1) m).trans ?_
  rw [show a+1-(a-1) = 2 by ring,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) h₁ _)
    (by positivity)

lemma curvature_upper (m : ℕ) (hm : 2 ≤ m) (a : ℤ) :
    |curvature m a| ≤ (m:ℝ)*(m-1:ℝ)*(1+|(a:ℝ)|)^(m-2) := by
  induction m,hm using Nat.le_induction with
  | base =>
    rw [show curvature 2 a = 2 by unfold curvature; ring]
    norm_num
  | succ m hm ih =>
    rw [curvature_succ]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    apply (add_le_add (mul_le_mul (show |(a:ℝ)| ≤ 1+|(a:ℝ)| by linarith) ih
      (abs_nonneg _) (by positivity)) (power_span m a)).trans
    rw [show m+1-2=m-1 by omega,show m-1 = m-2+1 by omega,pow_succ,Nat.cast_succ]
    exact le_of_eq (by ring)

end Competition

end TetrominoDeposition.Cell
