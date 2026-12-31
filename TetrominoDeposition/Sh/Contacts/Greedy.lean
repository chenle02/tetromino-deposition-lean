/-
Le Chen. T:sh-order. The product bound when every slab has a failed test. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.GreedyLocal
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical
open Cell (ClockField Bits fieldOf)
open Cell.BoxRedraw (strip)
open Cell.SpatialTest (IsLocal)

/-- Keep m − p as a real difference. After overshooting m the remaining
factor can exceed one, so the same identity pays for the last skip. -/
private lemma skip_product (a : ℝ) (m J p r : ℕ) :
    ENNReal.ofReal (Real.exp (-a * ((r : ℝ) / m)) / ((J : ℝ) + 1)) *
      ENNReal.ofReal (Real.exp (-a * (((m : ℝ) - ((p + r : ℕ) : ℝ)) / m))) =
    ENNReal.ofReal (Real.exp (-a * (((m : ℝ) - p) / m)) / ((J : ℝ) + 1)) := by
  have he : -a * ((r : ℝ) / m) + -a * (((m : ℝ) - ((p + r : ℕ) : ℝ)) / m) =
      -a * (((m : ℝ) - p) / m) := by
    rw [Nat.cast_add]
    ring
  rw [← ENNReal.ofReal_mul (by positivity), div_mul_eq_mul_div, ← Real.exp_add, he]

private lemma sum_shares (J : ℕ) (x : ℝ) :
    ∑ _j ∈ Finset.range (J+1), ENNReal.ofReal (x / ((J : ℝ) + 1)) =
      ENNReal.ofReal x := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), Nat.cast_add, Nat.cast_one,
    mul_div_cancel₀ _ (by positivity)]

/-- At each remaining slab p sum over the possible first levels j. The
factor paid by the first test accounts for exactly L·2^j slabs. Only the
events beginning at or beyond p + L·2^j need to be tested afterwards. -/
lemma allBad_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {B : Set ℤ} {s₀ ℓ : Time}
    {m J L : ℕ} {E : ℕ → ℕ → Set ClockField} {a : ℝ}
    (hc : MarkedClocks α P N M) (hL : 0 < L) (hJ : 2 ^ J ≤ m) (ha : 0 ≤ a)
    (hE : ∀ q < m, ∀ j ≤ J, IsLocal
      (strip B (blockEnd s₀ ℓ (q + L * 2^j)) (blockEnd s₀ ℓ q)) (E q j))
    (prob : ∀ q < m, ∀ j ≤ J, P {ω | fieldOf (N ω) (M ω) ∈ E q j} ≤
      ENNReal.ofReal (Real.exp (-a * (((L * 2^j : ℕ) : ℝ) / m)) / ((J : ℝ) + 1))) :
    P {ω | fieldOf (N ω) (M ω) ∈ allBad E m J 0} ≤ ENNReal.ofReal (Real.exp (-a)) := by
  let Q := fun p : ℕ => P {ω | fieldOf (N ω) (M ω) ∈ allBad E m J p}
  have last (p : ℕ) (hp : m ≤ p) :
      Q p ≤ ENNReal.ofReal (Real.exp (-a * (((m : ℝ) - p) / m))) := by
    refine le_trans prob_le_one ?_
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    apply Real.one_le_exp_iff.mpr
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ha)
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast hp)) (Nat.cast_nonneg m))
  have bound (k : ℕ) : ∀ p : ℕ, m ≤ p + k →
      Q p ≤ ENNReal.ofReal (Real.exp (-a * (((m : ℝ) - p) / m))) := by
    induction k with
    | zero => exact fun p hp => last p hp
    | succ k ih =>
      intro p hp
      rcases le_or_gt m p with h | h
      · exact last p h
      refine (allBad_step hc hJ hE h).trans ?_
      refine le_trans ?_ (sum_shares J (Real.exp (-a * (((m : ℝ) - p) / m)))).le
      refine Finset.sum_le_sum fun j hj => ?_
      have hpos : 0 < L * 2^j := Nat.mul_pos hL (by positivity)
      have rem := ih (p + L * 2^j) (by omega)
      have now := prob p h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      exact (mul_le_mul' now rem).trans_eq (skip_product a m J p (L * 2^j))
  have hpos : 0 < m := lt_of_lt_of_le (by positivity) hJ
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have H := bound m 0 (by simp)
  rw [Nat.cast_zero,sub_zero,div_self hm,mul_one] at H
  exact H

end TetrominoDeposition.Sh.Contacts
