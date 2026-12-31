/-
Le Chen. The deterministic block bound behind E:power-random-mean. For a
pinned profile P, a slope a, a block length k ≥ 1 and N = m / k + 1 blocks,
every j ≤ m splits as j = q k + r with q < N and r < k, and
|P j − a j| ≤ Σ_{b<N} |Y_b| + c + Σ_{b<N} (W_b − c)⁺, where Y_b = P((b+1)k) − P(bk) − a k is
  the centred block increment and W_b = Σ_{i<k} |grad P (bk+i)| + k|a| bounds the variation
  inside block b. Book, Chapter 14 (I6).
-/
module

public import TetrominoDeposition.Speed.SpatialAverage

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Speed

open Graphical

/-- The positive-side maximum of |P j − a j| over 0 ≤ j ≤ m. -/
def posMax (a : ℝ) (m : ℕ) (P : Profile ℝ) : ℝ :=
  (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one fun j => |P j - a * j|

/-- The centred increment over block b. -/
def blockInc (a : ℝ) (k b : ℕ) (P : Profile ℝ) : ℝ :=
  P ((b + 1) * k : ℕ) - P (b * k : ℕ) - a * k

/-- A bound for the variation inside block b. -/
def blockVar (a : ℝ) (k b : ℕ) (P : Profile ℝ) : ℝ :=
  (∑ i ∈ Finset.range k, |grad P ((b * k + i : ℕ) : ℤ)|) + k * |a|

lemma increment_le (P : Profile ℝ) (n r : ℕ) :
    |P ((n + r : ℕ) : ℤ) - P (n : ℤ)| ≤ ∑ i ∈ Finset.range r, |grad P ((n + i : ℕ) : ℤ)| := by
  have e : P ((n + r : ℕ) : ℤ) - P (n : ℤ) =
      ∑ i ∈ Finset.range r, grad P ((n + i : ℕ) : ℤ) := by
    have := Finset.sum_range_sub (fun i => P ((n + i : ℕ) : ℤ)) r
    simp only [Nat.add_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [grad]
    push_cast
    ring_nf
  rw [e]
  exact Finset.abs_sum_le_sum_abs _ _

lemma blockVar_ge (a : ℝ) {k : ℕ} (b : ℕ) {r : ℕ} (hr : r ≤ k) (P : Profile ℝ) :
    |P ((b * k + r : ℕ) : ℤ) - P ((b * k : ℕ) : ℤ) - a * r| ≤ blockVar a k b P := by
  have h1 := increment_le P (b * k) r
  have h2 : ∑ i ∈ Finset.range r, |grad P ((b * k + i : ℕ) : ℤ)| ≤
      ∑ i ∈ Finset.range k, |grad P ((b * k + i : ℕ) : ℤ)| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hr)
      fun _ _ _ => abs_nonneg _
  have h3 : |a * r| ≤ k * |a| := by
    rw [abs_mul, Nat.abs_cast, mul_comm]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hr) (abs_nonneg a)
  have h4 := abs_sub (P ((b * k + r : ℕ) : ℤ) - P ((b * k : ℕ) : ℤ)) (a * r)
  unfold blockVar
  linarith

lemma telescope_blocks (a : ℝ) (k q : ℕ) (P : Profile ℝ) (h0 : P 0 = 0) :
    P ((q * k : ℕ) : ℤ) - a * (q * k : ℕ) = ∑ b ∈ Finset.range q, blockInc a k b P := by
  have := Finset.sum_range_sub (fun b => P ((b * k : ℕ) : ℤ) - a * (b * k : ℕ)) q
  simp only [zero_mul, Nat.cast_zero, h0, mul_zero, sub_zero] at this
  rw [← this]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [blockInc]
  push_cast
  ring

/-- The block bound. -/
theorem posMax_le (a : ℝ) {k : ℕ} (hk : 0 < k) (m : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (P : Profile ℝ) (h0 : P 0 = 0) :
    posMax a m P ≤ (∑ b ∈ Finset.range (m / k + 1), |blockInc a k b P|) + c +
      ∑ b ∈ Finset.range (m / k + 1), max 0 (blockVar a k b P - c) := by
  refine Finset.sup'_le _ _ fun j hj => ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  set q := j / k
  set r := j % k
  have hjqr : j = q * k + r := by rw [mul_comm]; exact (Nat.div_add_mod j k).symm
  have hq : q < m / k + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right hjm)
  have hr : r ≤ k := (Nat.mod_lt j hk).le
  have e : P (j : ℤ) - a * j = (P ((q * k : ℕ) : ℤ) - a * (q * k : ℕ)) +
      (P ((q * k + r : ℕ) : ℤ) - P ((q * k : ℕ) : ℤ) - a * r) := by
    rw [hjqr]; push_cast; ring
  have hY : |P ((q * k : ℕ) : ℤ) - a * (q * k : ℕ)| ≤
      ∑ b ∈ Finset.range (m / k + 1), |blockInc a k b P| := by
    rw [telescope_blocks a k q P h0]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hq.le)
      fun _ _ _ => abs_nonneg _
  have hW : blockVar a k q P ≤ c + ∑ b ∈ Finset.range (m / k + 1), max 0 (blockVar a k b P - c) := by
    have := Finset.single_le_sum (f := fun b => max 0 (blockVar a k b P - c))
      (fun _ _ => le_max_left _ _) (Finset.mem_range.2 hq)
    have := le_max_right 0 (blockVar a k q P - c)
    linarith
  have hV := blockVar_ge a q hr P
  rw [e]
  have := abs_add_le (P ((q * k : ℕ) : ℤ) - a * (q * k : ℕ))
    (P ((q * k + r : ℕ) : ℤ) - P ((q * k : ℕ) : ℤ) - a * r)
  linarith

end TetrominoDeposition.Speed
