/-
Le Chen. The split between reachability and a terminal maximizing path. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerConnectionTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell.PowerConnection

open Graphical SpatialTest

/-- With this choice a trip lasting j uses h units of time for the initial
connection. The expected reach on either side is four times τ j. -/
def factor (α : unitInterval) (v : ℝ) : ℝ := (α : ℝ) / (64 * (1 + v))

lemma factor_pos {α : unitInterval} {v : ℝ} (ha : 0 < (α : ℝ)) (hv : 0 ≤ v) :
    0 < factor α v := by unfold factor; positivity

structure Scale (α : unitInterval) where
  v : ℝ
  ε : ℝ
  W : ℝ
  L : Time
  ha : 0 < (α : ℝ)
  hv : 0 ≤ v
  he : 0 < ε
  he1 : ε ≤ 1
  size : 4 * (1 + v) ≤ ε * L
  hw : 0 ≤ W
  cap : W ≤ factor α v / 4 * ε ^ 2 * L

namespace Scale

variable {α : unitInterval} (S : Scale α)

def τ : ℝ := factor α S.v * S.ε

def early (j : ℝ) : ℝ := S.ε * j / (16 * (1 + S.v))

lemma room : 4 ≤ S.ε * S.L := by linarith [S.size, S.hv]

lemma large : 1 ≤ (S.L : ℝ) := by nlinarith [S.room, S.he1, S.L.coe_nonneg]

lemma positive : 0 < (S.L : ℝ) := lt_of_lt_of_le zero_lt_one S.large

lemma small : S.ε * (S.L : ℝ) ≤ S.L := mul_le_of_le_one_left S.L.coe_nonneg S.he1

lemma τ_pos : 0 < S.τ := mul_pos (factor_pos S.ha S.hv) S.he

lemma τ_le : S.τ ≤ S.ε / 64 := by
  have h : factor α S.v ≤ 1 / 64 := by
    rw [factor, div_le_iff₀ (show 0 < 64 * (1 + S.v) by linarith [S.hv])]
    linarith [S.hv, show (α : ℝ) ≤ 1 from α.2.2]
  unfold τ
  linarith [mul_le_mul_of_nonneg_right h S.he.le]

lemma τ_one : S.τ ≤ 1 := by linarith [S.τ_le, S.he1]

lemma width : 4 * S.W ≤ S.τ * (S.ε * S.L) := by
  unfold τ
  linarith only [S.cap]

lemma narrow : S.W ≤ S.L := by
  have lo := mul_nonneg S.he.le S.L.coe_nonneg
  linarith [S.width, mul_le_of_le_one_left lo S.τ_one, S.small]

lemma early_pos {j : ℝ} (hj : 0 < j) : 0 < S.early j := by
  have := S.hv
  have := S.he
  unfold early
  positivity

lemma early_time (j : ℝ) : 16 * (1 + S.v) * S.early j = S.ε * j := by
  exact mul_div_cancel₀ _ (by linarith [S.hv])

lemma mean (j : ℝ) : (α : ℝ) * S.early j = 4 * S.τ * j := by
  have hv : 0 < 1 + S.v := by linarith [S.hv]
  unfold early τ factor
  field_simp
  ring

lemma short {j : ℝ} (hj : 0 < j) : S.early j ≤ j / 2 := by
  nlinarith [S.early_time j, S.early_pos hj, S.hv, S.he1]

end Scale

end TetrominoDeposition.Cell.PowerConnection
