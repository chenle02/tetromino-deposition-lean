/-
Le Chen. One exponential rate for search, reach and the terminal path. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerConnectionSplit
public import TetrominoDeposition.Cell.PowerConnectionPoisson

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell.PowerConnection

open Graphical SpatialTest

/-- The three numerical constants of the plain estimate in F12a. -/
structure Decay where
  D : ℝ
  K : ℝ
  k : ℝ
  hd : 0 < D
  hK : 0 < K
  hk : 0 < k

namespace Decay

variable {α : unitInterval} (H : Decay) (S : Scale α)

def power : ℝ := H.D + 2

def coef (α : unitInterval) (v : ℝ) : ℝ :=
  min 1 (min (H.k * factor α v ^ H.D / 4) (rate * factor α v))

def toll (ε L : ℝ) := ε ^ H.power * L

lemma power_pos : 0 < H.power := by unfold power; linarith [H.hd]

lemma coef_pos {v : ℝ} (ha : 0 < (α : ℝ)) (hv : 0 ≤ v) : 0 < H.coef α v := by
  have hm := factor_pos ha hv
  exact lt_min zero_lt_one (lt_min
    (div_pos (mul_pos H.hk (Real.rpow_pos_of_pos hm _)) (by norm_num)) (mul_pos rate_pos hm))

lemma toll_pos : 0 < H.toll S.ε S.L := mul_pos (Real.rpow_pos_of_pos S.he _) S.positive

lemma toll_le : H.toll S.ε S.L ≤ S.L := by
  have h : S.ε ^ H.power ≤ 1 := Real.rpow_le_one S.he.le S.he1 H.power_pos.le
  exact mul_le_of_le_one_left S.L.coe_nonneg h

lemma search_exponent : H.coef α S.v * H.toll S.ε S.L ≤ S.L :=
  (mul_le_of_le_one_left (H.toll_pos S).le (min_le_left _ _)).trans (H.toll_le S)

variable {S} {a b : Time}

lemma initial_exponent (h : Span S a b) :
    H.coef α S.v * H.toll S.ε S.L ≤ rate * ((α : ℝ) * ((middle S a b : ℝ) - a)) := by
  have hm := factor_pos S.ha S.hv
  have ht : H.toll S.ε S.L ≤ S.ε ^ 2 * (S.L : ℝ) := by
    have he := Real.rpow_le_rpow_of_exponent_ge S.he S.he1
      (show (2 : ℝ) ≤ H.power by unfold power; linarith [H.hd])
    rw [Real.rpow_two] at he
    exact mul_le_mul_of_nonneg_right he S.L.coe_nonneg
  have le : H.coef α S.v ≤ rate * factor α S.v :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine (mul_le_mul le ht (H.toll_pos S).le (mul_pos rate_pos hm).le).trans ?_
  rw [h.left, S.mean, mul_assoc rate]
  apply mul_le_mul_of_nonneg_left _ rate_pos.le
  unfold Scale.τ
  linarith only [mul_le_mul_of_nonneg_left h.lo (mul_pos hm S.he).le,
    mul_pos (mul_pos hm S.he) h.pos]

lemma terminal_exponent (h : Span S a b) :
    H.coef α S.v * H.toll S.ε S.L ≤ H.k * S.τ ^ H.D * ((b : ℝ) - middle S a b) := by
  have hm := factor_pos S.ha S.hv
  have he : S.ε ^ H.power ≤ S.ε ^ H.D * S.ε := by
    rw [← Real.rpow_add_one S.he.ne']
    exact Real.rpow_le_rpow_of_exponent_ge S.he S.he1 (by unfold power; linarith)
  have ht := mul_le_mul_of_nonneg_right he S.L.coe_nonneg
  have le : H.coef α S.v ≤ H.k * factor α S.v ^ H.D / 4 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hn := mul_pos H.hk (Real.rpow_pos_of_pos hm H.D)
  refine (mul_le_mul le ht (H.toll_pos S).le (by positivity)).trans ?_
  have hu : S.ε * (S.L : ℝ) / 4 ≤ (b : ℝ) - middle S a b :=
    by linarith only [h.lo, h.right]
  calc
    _ = H.k * S.τ ^ H.D * (S.ε * S.L / 4) := by
      rw [Scale.τ, Real.mul_rpow hm.le S.he.le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hu (mul_pos H.hk (Real.rpow_pos_of_pos S.τ_pos _)).le

end Decay

end TetrominoDeposition.Cell.PowerConnection
