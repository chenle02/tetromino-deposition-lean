/-
Le Chen. Numerical estimates for the lower bound on a long fixed count. Book, Chapter 6.
-/
module

public import TetrominoDeposition.Ring.SpreadTarget
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring

def radiusBase (L : ℕ) : ℝ := 15 + 8 * Real.log (16 * (L : ℝ)^2)
def radiusBound (L i : ℕ) : ℝ := radiusBase L + 576 * (i : ℝ) / (L : ℝ)

variable {L i : ℕ}

lemma radiusBase_pos (L : ℕ) [NeZero L] : 0 < radiusBase L := by
  have h : (1 : ℝ) ≤ L := Nat.one_le_cast.mpr (NeZero.pos L)
  have hsq := pow_le_pow_left₀ zero_le_one h 2
  have he : 0 ≤ Real.log (16 * (L : ℝ)^2) := Real.log_nonneg (by linarith only [hsq])
  unfold radiusBase
  positivity

private lemma sqrt_large (hL : 2048 ≤ L) : 45 ≤ Real.sqrt L := by
  have hl : (2048 : ℝ) ≤ L := by exact_mod_cast hL
  exact Real.le_sqrt_of_sq_le (by linarith only [hl])

private lemma log_two_upper : Real.log 2 ≤ 7/10 :=
  Real.log_two_lt_d9.le.trans (by norm_num)

private lemma log_thirtytwo : Real.log 32 = 5 * Real.log 2 := by
  rw [show (32 : ℝ) = 2^5 by norm_num, Real.log_pow]
  norm_num

/-- Use the tangent bound for the logarithm at 32 on the square root scale. -/
lemma radiusBase_le_sqrt (hL : 2048 ≤ L) : radiusBase L ≤ 4 * Real.sqrt L := by
  have hl : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2^4 by norm_num, Real.log_pow]
    norm_num
  have ht := Real.log_le_sub_one_of_pos
    (div_pos (Real.sqrt_pos.mpr hl) (by norm_num : (0 : ℝ) < 32))
  rw [Real.log_div (Real.sqrt_pos.mpr hl).ne' (by norm_num : (32 : ℝ) ≠ 0), Real.log_sqrt hl.le,
    log_thirtytwo] at ht
  rw [radiusBase, Real.log_mul (by norm_num : (16 : ℝ) ≠ 0) (pow_ne_zero 2 hl.ne'),
    h16, Real.log_pow, Nat.cast_two]
  linarith only [ht, log_two_upper, sqrt_large hL]

lemma radiusBound_le_quarter (hL : 2048 ≤ L) (hi : i < (L^2+4095)/4096) :
    radiusBound L i ≤ (L : ℝ)/4 := by
  have hl : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hd : (i+1)*4096 ≤ L^2+4095 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 4096)).mp hi
  have hi' : (i : ℝ)*4096 ≤ (L : ℝ)^2 := by
    have hcast : ((i:ℝ)+1)*4096 ≤ (L:ℝ)^2+4095 := by exact_mod_cast hd
    linarith only [hcast]
  have ht : 576 * (i : ℝ) / (L : ℝ) ≤ (9/64) * (L : ℝ) := by
    rw [div_le_iff₀ hl]
    linarith only [hi']
  have hs := mul_le_mul_of_nonneg_right (sqrt_large hL) (Real.sqrt_nonneg (L : ℝ))
  rw [Real.mul_self_sqrt hl.le] at hs
  unfold radiusBound
  linarith only [ht, hs, radiusBase_le_sqrt hL, hl]

/-- With x denoting the increment inside the last logarithm, the base
estimate gives √L ≤ 32x and x ≥ 1. Thus log(1+L) ≤ 13 log(1+x). -/
lemma lower_log_large (hL : 2048 ≤ L) :
    Real.log (1 + (L : ℝ)) / 32768 ≤
      Real.log (1 + 576 * (L : ℝ) / (4096 * radiusBase L)) / 2304 := by
  have : NeZero L := ⟨by omega⟩
  have hlarge : (2048 : ℝ) ≤ L := by exact_mod_cast hL
  have hl : (0 : ℝ) < L := by linarith only [hlarge]
  let x := 576 * (L : ℝ) / (4096 * radiusBase L)
  have hm : Real.sqrt L * radiusBase L ≤ 4 * (L : ℝ) := by
    refine (mul_le_mul_of_nonneg_left (radiusBase_le_sqrt hL) (Real.sqrt_nonneg _)).trans_eq ?_
    rw [mul_left_comm, Real.mul_self_sqrt hl.le]
  have hs : Real.sqrt L / 32 ≤ x := by
    unfold x
    rw [le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4096) (radiusBase_pos L))]
    linarith only [hm, hl]
  have hx : 1 ≤ x := by linarith only [hs, sqrt_large hL]
  have hx' : 0 < 1 + x := by linarith only [hx]
  have ha := Real.log_le_log (by positivity : (0 : ℝ) < 1 + (L : ℝ))
    (show 1 + (L : ℝ) ≤ 2 * (L : ℝ) by linarith only [hlarge])
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hl.ne'] at ha
  have hb := Real.log_le_log (Real.sqrt_pos.mpr hl)
    (show Real.sqrt L ≤ 32 * (1 + x) by linarith only [hs])
  rw [Real.log_sqrt hl.le, Real.log_mul (by norm_num : (32 : ℝ) ≠ 0) hx'.ne', log_thirtytwo] at hb
  have hc := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
    (show 2 ≤ 1 + x by linarith only [hx])
  have hn := Real.log_nonneg (show 1 ≤ 1 + x by linarith only [hx])
  change Real.log (1 + (L : ℝ)) / 32768 ≤ Real.log (1 + x) / 2304
  linarith only [ha, hb, hc, hn]

lemma lower_log_small (hL : 3 ≤ L) (hu : L < 2048) :
    Real.log (1 + (L : ℝ)) / 32768 ≤ 1 / (2 * (L : ℝ)) := by
  have hl : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hs : 1 + (L : ℝ) ≤ 2048 := by exact_mod_cast (show 1 + L ≤ 2048 by omega)
  have he := Real.log_le_log (by positivity) hs
  have hp : Real.log 2048 = 11 * Real.log 2 := by
    rw [show (2048 : ℝ) = 2^11 by norm_num, Real.log_pow]
    norm_num
  calc
    _ ≤ (8 : ℝ)/32768 := by linarith only [he, hp, log_two_upper]
    _ ≤ _ := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (L : ℝ))]
      linarith only [hs]

end TetrominoDeposition.Ring
