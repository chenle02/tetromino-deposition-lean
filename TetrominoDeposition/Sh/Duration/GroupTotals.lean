/-
Le Chen. Sum the centred rewards over a successful group, with and without an output
outside the shortfall interval. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Cell.PhysicalScaleRatioArith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Duration

open Cell.PhysicalScaleRatio (case1_false case2_false)

variable {k : ℕ} {B δ η A Mp MpP Ms ML eps X : ℝ}

/-- The coordinates below run from the earliest cut 0 to the latest k.
Thus the absolute endpoint at k plus the total variation is the book's Z. -/
lemma group_position (x : ℕ → ℝ) {j : ℕ} (hj : j ≤ k) :
    |x j| ≤ |x k| + ∑ i ∈ Finset.range k, |x i - x (i+1)| := by
  induction k with
  | zero =>
    have hj' : j = 0 := Nat.eq_zero_of_le_zero hj
    simp [hj']
  | succ k ih =>
    by_cases h : j = k+1
    · subst j
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    · have hle := ih (by omega)
      rw [Finset.sum_range_succ]
      linarith only [hle, abs_sub_abs_le_abs_sub (x k) (x (k+1))]

lemma group_short_sum (x f : ℕ → ℝ)
    (hh : ∀ j < k, f (j+1) - f j + η * |x j - x (j+1)| / B ≤ -δ * B) :
    f k - f 0 + η * (∑ j ∈ Finset.range k, |x j - x (j+1)|) / B ≤ -(k * δ * B) := by
  have h := Finset.sum_le_sum (s := Finset.range k) fun j hj => hh j (Finset.mem_range.mp hj)
  rw [Finset.sum_add_distrib, Finset.sum_range_sub, ← Finset.sum_div, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  exact h.trans_eq (by ring)

lemma group_upper_sum (x f : ℕ → ℝ)
    (hh : ∀ j < k, f (j+1) - f j ≤
      Mp * B + eps * |x (j+1)| / (k * B) - |x j - x (j+1)| / (2 * B)) :
    f k - f 0 ≤ k * Mp * B +
      eps * (∑ j ∈ Finset.range k, |x (j+1)|) / (k * B) -
      (∑ j ∈ Finset.range k, |x j - x (j+1)|) / (2 * B) := by
  have h := Finset.sum_le_sum (s := Finset.range k) fun j hj => hh j (Finset.mem_range.mp hj)
  rw [Finset.sum_range_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_div,
    ← Finset.mul_sum, ← Finset.sum_div] at h
  exact h.trans_eq (by ring)

/-- f is the sequence of centred flat heights on the maximizing chain,
and X is the centred height at the requested output. -/
lemma group_sum_false (x f : ℕ → ℝ) (hB : 0 < B) (he : 0 ≤ eps) (heη : eps ≤ η)
    (he4 : eps ≤ 1/4) (hc : 0 < 1/4 - 2*eps) (hk : 1 ≤ k)
    (hkδ : MpP + Ms - k*δ < -ML)
    (hA : MpP + Ms + k*Mp - (1/4-2*eps)*A < -ML)
    (hpre : f 0 ≤ MpP * B + eps * |x 0| / B)
    (hlow : -(ML * B) ≤ X)
    (hsuf : X - f k ≤ Ms * B - |x k| / (4 * B))
    (hblk : ∀ j < k,
      (|x (j+1)| ≤ A * B^2 → f (j+1) - f j + η * |x j - x (j+1)| / B ≤ -δ * B) ∧
      f (j+1) - f j ≤ Mp * B + eps * |x (j+1)| / (k * B) -
        |x j - x (j+1)| / (2 * B)) : False := by
  let D := ∑ j ∈ Finset.range k, |x j - x (j+1)|
  have hd : 0 ≤ D := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hx : |x 0| ≤ |x k| + D := group_position x (Nat.zero_le k)
  by_cases h : A * B^2 < |x k| + D
  · have hk' : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from hk)
    have hY : (∑ j ∈ Finset.range k, |x (j+1)|) ≤ k * (|x k| + D) := by
      calc
        _ ≤ ∑ _j ∈ Finset.range k, (|x k| + D) :=
          Finset.sum_le_sum fun _ hj => group_position x (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hu := group_upper_sum x f fun j hj => (hblk j hj).2
    refine case2_false hB hk' he hc hd rfl h hY hx hlow ?_ hA
    rw [add_mul MpP Ms B]
    dsimp only [D]
    linarith only [hpre,hsuf,hu]
  · have hi (j : ℕ) (hj : j < k) : |x (j+1)| ≤ A * B^2 :=
      (group_position x (Nat.succ_le_of_lt hj)).trans (le_of_not_gt h)
    have hu := group_short_sum x f fun j hj => (hblk j hj).1 (hi j hj)
    refine case1_false hB he heη he4 hd (abs_nonneg (x k)) hx hlow ?_ hkδ
    rw [add_mul MpP Ms B]
    dsimp only [D]
    linarith only [hpre,hsuf,hu]

end TetrominoDeposition.Sh.Duration
