/-
Le Chen. Time reserved for the connection and its price. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerConnectionScale

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell.PowerConnection

open Graphical SpatialTest

variable {α : unitInterval} {S : Scale α} {a b : Time}

/-- Rounding moves the two endpoints inwards by at most one each. -/
structure Span (S : Scale α) (a b : Time) : Prop where
  lo : S.ε * S.L / 2 ≤ (b : ℝ) - a
  hi : (b : ℝ) - a ≤ S.L

def middle (S : Scale α) (a b : Time) : Time :=
  a + (S.early ((b : ℝ) - a)).toNNReal

namespace Span

variable (H : Span S a b)

include H

lemma length : 2 ≤ (b : ℝ) - a := by linarith [H.lo, S.room]

lemma pos : 0 < (b : ℝ) - a := by linarith [H.length]

lemma ordered : a ≤ b := by exact_mod_cast (sub_pos.mp H.pos).le

lemma left :
    (middle S a b : ℝ) - a = S.early ((b : ℝ) - a) := by
  unfold middle
  rw [NNReal.coe_add, Real.coe_toNNReal _ (S.early_pos H.pos).le]
  ring

lemma right : ((b : ℝ) - a) / 2 ≤ (b : ℝ) - middle S a b := by
  linarith only [H.left, S.short H.pos]

lemma split : a ≤ middle S a b ∧ middle S a b ≤ b := by
  constructor
  · exact le_self_add
  · exact_mod_cast (sub_nonneg.mp (show 0 ≤ (b : ℝ) - middle S a b by
      linarith [H.right, H.length]))

lemma late : 1 ≤ b - middle S a b := by
  rw [← NNReal.coe_le_coe, NNReal.coe_one, NNReal.coe_sub H.split.2]
  linarith [H.right, H.length]

lemma start_room : 2 * S.W + S.τ * ((b : ℝ) - middle S a b) ≤
    (α : ℝ) * ((middle S a b : ℝ) - a) / 2 := by
  rw [H.left, S.mean]
  have e : (a : ℝ) ≤ middle S a b := by exact_mod_cast H.split.1
  linarith only [S.width, mul_le_mul_of_nonneg_left H.lo S.τ_pos.le,
    mul_le_mul_of_nonneg_left e S.τ_pos.le]

lemma last_price :
    S.v * ((b : ℝ) - a + 2) - S.ε * S.L ≤
      S.v * ((b : ℝ) - middle S a b) - S.τ * ((b : ℝ) - middle S a b) := by
  have e : (a : ℝ) ≤ middle S a b := by exact_mod_cast H.split.1
  have hu := mul_le_mul_of_nonneg_left H.hi S.he.le
  have hτ := mul_le_mul_of_nonneg_right S.τ_le H.pos.le
  have h₀ := mul_le_mul_of_nonneg_left e S.τ_pos.le
  have he := S.early_time ((b : ℝ) - a)
  rw [← H.left] at he
  linarith only [he, hu, hτ, h₀, S.size, S.hv, e]

lemma range : S.τ * ((b : ℝ) - middle S a b) ≤ S.L := by
  have ha : (a : ℝ) ≤ middle S a b := by exact_mod_cast H.split.1
  linarith [H.hi, mul_le_mul_of_nonneg_left ha S.τ_pos.le,
    mul_le_of_le_one_left H.pos.le S.τ_one]

end Span

end TetrominoDeposition.Cell.PowerConnection
