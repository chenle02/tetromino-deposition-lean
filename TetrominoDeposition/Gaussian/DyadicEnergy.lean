/-
Le Chen. The limiting variance per unit length from dyadic rescaling. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.GaussianTarget
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace TetrominoDeposition.Gaussian

private def dyadicValue (v : ℕ → ℝ) (l r : ℕ) : ℝ :=
  v (2^r * l) / (2 : ℝ)^r

private lemma dyadic_power {x : ℝ} (hx : 0 ≤ x) (δ : ℝ) (r : ℕ) :
    ((2 : ℝ)^r * x) ^ (1-δ) / (2 : ℝ)^r = x ^ (1-δ) * ((2 : ℝ) ^ (-δ))^r := by
  have ht : 0 < (2 : ℝ)^r := pow_pos zero_lt_two _
  rw [Real.mul_rpow ht.le hx, mul_comm _ (x ^ (1-δ)), mul_div_assoc,
    ← Real.rpow_sub_one ht.ne', show (1-δ)-1 = -δ by ring,
    ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (r : ℝ),
    Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]

section

variable {v : ℕ → ℝ} {C δ : ℝ}

/-- Dividing the error at scale 2^r by 2^r gives geometric decay. -/
private lemma dyadic_error
    (ha : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j →
      |v (i+j) - v i - v j| ≤ C * ((i : ℝ)+j) ^ (1-δ))
    {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (r : ℕ) :
    |dyadicValue v (i+j) r - dyadicValue v i r - dyadicValue v j r| ≤
      (C * ((i : ℝ)+j) ^ (1-δ)) * ((2 : ℝ) ^ (-δ))^r := by
  have hp : 1 ≤ (2 : ℕ)^r := one_le_pow₀ (by norm_num)
  have ht : 0 < (2 : ℝ)^r := pow_pos zero_lt_two _
  have h := ha (2^r*i) (2^r*j) (one_le_mul_of_one_le_of_one_le hp hi)
    (one_le_mul_of_one_le_of_one_le hp hj)
  unfold dyadicValue
  rw [Nat.mul_add, ← sub_div, ← sub_div, abs_div, abs_of_pos ht]
  refine (div_le_div_of_nonneg_right h ht.le).trans_eq ?_
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_add, mul_div_assoc,
    dyadic_power (show 0 ≤ (i : ℝ) + j by positivity) δ r, mul_assoc]

private lemma dyadic_step
    (ha : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j →
      |v (i+j) - v i - v j| ≤ C * ((i : ℝ)+j) ^ (1-δ))
    {l : ℕ} (hl : 1 ≤ l) (r : ℕ) :
    dist (dyadicValue v l r) (dyadicValue v l (r+1)) ≤
      (C * (2 : ℝ) ^ (1-δ) / 2 * (l : ℝ) ^ (1-δ)) * ((2 : ℝ) ^ (-δ))^r := by
  have he : dyadicValue v l (r+1) = dyadicValue v (l+l) r / 2 := by
    unfold dyadicValue
    rw [pow_succ (2 : ℕ), Nat.mul_assoc, two_mul l, pow_succ (2 : ℝ), div_div]
  have h := dyadic_error ha hl hl r
  rw [← two_mul (l : ℝ), Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg l)] at h
  have hd (x y : ℝ) : |x - y/2| = |y - x - x| / 2 := by
    rw [show x - y/2 = -(y - x - x)/2 by ring, abs_div, abs_neg, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  rw [Real.dist_eq, he, hd]
  exact (div_le_div_of_nonneg_right h zero_le_two).trans_eq (by ring)

end

/-- The limits on positive integer lengths are additive. Their value at
one therefore determines the variance per unit length on every scale. -/
lemma dyadic_energy {v : ℕ → ℝ} {c C δ : ℝ} (hc : 0 < c) (hC : 0 < C) (hd : 0 < δ)
    (hb : ∀ l : ℕ, 1 ≤ l → c * (l : ℝ) ≤ v l)
    (ha : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j →
      |v (i+j) - v i - v j| ≤ C * ((i : ℝ)+j) ^ (1-δ)) :
    ∃ D K : ℝ, 0 < D ∧ 0 < K ∧
      ∀ l : ℕ, 1 ≤ l → |v l / l - D| ≤ K * (l : ℝ) ^ (-δ) := by
  let q := (2 : ℝ) ^ (-δ)
  let F (l : ℕ) := limUnder atTop (dyadicValue v l)
  have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hd)
  have hq₀ : 0 ≤ q := Real.rpow_nonneg zero_le_two _
  have ht (l : ℕ) (hl : 1 ≤ l) : Tendsto (dyadicValue v l) atTop (𝓝 (F l)) :=
    (cauchySeq_of_le_geometric q _ hq (dyadic_step ha hl)).tendsto_limUnder
  have hadd (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) : F (i+j) = F i + F j := by
    have he : Tendsto (fun r : ℕ => (C * ((i : ℝ)+j) ^ (1-δ)) * q^r) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq).const_mul
        (C * ((i : ℝ)+j) ^ (1-δ))
    have hz : Tendsto (fun r =>
        |dyadicValue v (i+j) r - dyadicValue v i r - dyadicValue v j r|) atTop (𝓝 0) :=
      squeeze_zero (fun _ => abs_nonneg _) (dyadic_error ha hi hj) he
    have hdif := (((ht (i+j) (by omega)).sub (ht i hi)).sub (ht j hj)).abs
    have hzero := abs_eq_zero.mp (tendsto_nhds_unique hdif hz)
    linarith only [hzero]
  have hmul (l : ℕ) (hl : 1 ≤ l) : F l = (l : ℝ) * F 1 := by
    induction l, hl using Nat.le_induction with
    | base => simp
    | succ n hn ih => rw [hadd n 1 hn le_rfl, ih, Nat.cast_succ, add_mul, one_mul]
  have hD : c ≤ F 1 := by
    apply ge_of_tendsto (ht 1 le_rfl)
    refine Eventually.of_forall fun r => ?_
    rw [dyadicValue, Nat.mul_one, le_div_iff₀ (pow_pos (zero_lt_two : (0 : ℝ) < 2) r)]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hb (2^r) (one_le_pow₀ (by norm_num))
  refine ⟨F 1, (C * (2 : ℝ) ^ (1-δ) / 2) / (1-q), hc.trans_le hD,
    div_pos (by positivity) (sub_pos.mpr hq), ?_⟩
  intro l hl
  have h := dist_le_of_le_geometric_of_tendsto₀ q _ hq (dyadic_step ha hl) (ht l hl)
  have hinit : dyadicValue v l 0 = v l := by simp [dyadicValue]
  rw [Real.dist_eq, hinit, hmul l hl] at h
  have hl' : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have he : v l / l - F 1 = (v l - (l : ℝ) * F 1) / l := by
    rw [sub_div, mul_div_cancel_left₀ _ hl'.ne']
  rw [he, abs_div, abs_of_pos hl']
  refine (div_le_div_of_nonneg_right h hl'.le).trans_eq ?_
  have hr : (l : ℝ) ^ (1-δ) / l = (l : ℝ) ^ (-δ) := by
    rw [← Real.rpow_sub_one hl'.ne', show (1-δ)-1 = -δ by ring]
  rw [← hr]
  ring

end TetrominoDeposition.Gaussian
