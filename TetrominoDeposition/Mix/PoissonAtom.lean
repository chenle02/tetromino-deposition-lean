/-
Le Chen. The largest atom of a Poisson count, and the atoms of the S
count in units of √α with one constant for all fractions. Book, Chapter 19 and the first step
of L:mix-n-g02.
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Mix

variable {x : ℝ≥0}

lemma atom_step (x : ℝ≥0) (n : ℕ) : (poissonMeasure x).real {n+1} * ((n : ℝ) + 1) =
    (poissonMeasure x).real {n} * x := by
  rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton, Nat.factorial_succ, pow_succ]
  push_cast
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- The largest atom is at the integer part of the mean. -/
lemma atom_mode (x : ℝ≥0) (n : ℕ) :
    (poissonMeasure x).real {n} ≤ (poissonMeasure x).real {⌊(x : ℝ)⌋₊} := by
  have h0 (k : ℕ) : 0 ≤ (poissonMeasure x).real {k} := measureReal_nonneg
  have up (k : ℕ) (hk : k + 1 ≤ ⌊(x : ℝ)⌋₊) :
      (poissonMeasure x).real {k} ≤ (poissonMeasure x).real {k+1} := by
    have h1 : (k : ℝ) + 1 ≤ x := by
      exact_mod_cast (Nat.le_floor_iff x.coe_nonneg).mp hk
    have h2 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have := atom_step x k
    nlinarith [mul_le_mul_of_nonneg_left h1 (h0 k)]
  have down (k : ℕ) (hk : ⌊(x : ℝ)⌋₊ ≤ k) :
      (poissonMeasure x).real {k+1} ≤ (poissonMeasure x).real {k} := by
    have h1 : (x : ℝ) ≤ (k : ℝ) + 1 := (Nat.lt_floor_add_one _).le.trans (by gcongr)
    have h2 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have := atom_step x k
    nlinarith [mul_le_mul_of_nonneg_left h1 (h0 k)]
  rcases le_total n ⌊(x : ℝ)⌋₊ with h | h
  · refine Nat.decreasingInduction (motive := fun k _ => (poissonMeasure x).real {k} ≤
      (poissonMeasure x).real {⌊(x : ℝ)⌋₊}) (fun k hk ih => (up k hk).trans ih) le_rfl h
  · induction n, h using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (down k hk).trans ih

/-- Every atom is at most e/√x. For x < 1 this is no information. -/
theorem atom_le (hx : 0 < x) (n : ℕ) :
    (poissonMeasure x).real {n} ≤ Real.exp 1 / √(x : ℝ) := by
  have hx' : 0 < (x : ℝ) := hx
  obtain ⟨s,hs⟩ : ∃ s, s = √(x : ℝ) := ⟨_,rfl⟩
  have hs0 : 0 < s := hs ▸ Real.sqrt_pos.mpr hx'
  have hss : s * s = x := hs ▸ Real.mul_self_sqrt hx'.le
  obtain ⟨m,hm⟩ : ∃ m, m = ⌊(x : ℝ)⌋₊ := ⟨_,rfl⟩
  have hmx : (m : ℝ) ≤ x := hm ▸ Nat.floor_le hx'.le
  let p := fun k : ℕ => (poissonMeasure x).real {k}
  have hp (k) : 0 ≤ p k := measureReal_nonneg
  have near (k : ℕ) (hk : (k : ℝ) ≤ s) : p m ≤ Real.exp (k / s) * p (m+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast at hk
      refine (ih (by linarith)).trans ?_
      have h1 : p (m+k+1) * (((m+k : ℕ) : ℝ) + 1) = p (m+k) * x := atom_step x (m+k)
      push_cast at h1
      have h2 : (m : ℝ) + k + 1 ≤ x * Real.exp (1/s) := by
        have h3 := Real.add_one_le_exp (1/s)
        have h4 : (x : ℝ) * (1/s + 1) = s + x := by
          rw [← hss]; field_simp
        have := mul_le_mul_of_nonneg_left h3 hx'.le
        linarith
      have h5 : p (m+k) ≤ Real.exp (1/s) * p (m+k+1) := by
        refine le_of_mul_le_mul_right ?_ hx'
        rw [← h1]
        have := mul_le_mul_of_nonneg_left h2 (hp (m+k+1))
        linarith
      calc Real.exp (k/s) * p (m+k) ≤ Real.exp (k/s) * (Real.exp (1/s) * p (m+k+1)) := by gcongr
        _ = Real.exp (((k+1 : ℕ) : ℝ)/s) * p (m+(k+1)) := by
          rw [← mul_assoc, ← Real.exp_add, ← add_div]; push_cast; rfl
  have sum : (∑ k ∈ Finset.range (⌊s⌋₊+1), p (m+k)) ≤ 1 := by
    have h1 := sum_measureReal_singleton (μ := poissonMeasure x)
      ((Finset.range (⌊s⌋₊+1)).map (addLeftEmbedding m))
    rw [Finset.sum_map] at h1
    exact h1.trans_le measureReal_le_one
  have low : (⌊s⌋₊+1 : ℕ) * p m ≤ Real.exp 1 := by
    have h1 : (∑ _k ∈ Finset.range (⌊s⌋₊+1), p m) ≤
        ∑ k ∈ Finset.range (⌊s⌋₊+1), Real.exp 1 * p (m+k) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk' : (k : ℝ) ≤ s := (Nat.le_floor_iff hs0.le).mp
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      refine (near k hk').trans (mul_le_mul_of_nonneg_right ?_ (hp _))
      exact Real.exp_le_exp.mpr ((div_le_one hs0).mpr hk')
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at h1
    exact h1.trans (by nlinarith [Real.exp_pos 1])
  refine (atom_mode x n).trans ?_
  rw [← hs, ← hm, le_div_iff₀ hs0, mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (hp m)) low
  push_cast
  exact (Nat.lt_floor_add_one s).le

/-- The atoms of the S count of the sticky time v ≤ 1 at the fraction a have mass at most
(2e/√v)√a, for small and for large rates. -/
theorem sticky_atom {a v : ℝ} (ha : 0 < a) (hv : 0 < v) (hv1 : v ≤ 1)
    (hx : (x : ℝ) = v * ((1 - a) / a)) (n : ℕ) :
    (poissonMeasure x).real {n} ≤ 2 * Real.exp 1 / √v * √a := by
  have hsv : 0 < √v := Real.sqrt_pos.mpr hv
  have hsa : 0 < √a := Real.sqrt_pos.mpr ha
  have e : a * x = v * (1 - a) := by rw [hx]; field_simp
  rw [div_mul_eq_mul_div, le_div_iff₀ hsv]
  rcases le_or_gt 1 (x : ℝ) with h | h
  · have hx0 : 0 < x := lt_of_lt_of_le one_pos (by exact_mod_cast h)
    have hsx : 0 < √(x : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hx0)
    have h1 := (le_div_iff₀ hsx).mp (atom_le hx0 n)
    have h2 : √v ≤ 2 * (√a * √(x : ℝ)) := by
      rw [← Real.sqrt_mul ha.le, e]
      refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
      have : 0 ≤ v * (1 - a) := e ▸ by positivity
      rw [mul_pow, Real.sq_sqrt this]
      nlinarith
    have h0 : 0 ≤ (poissonMeasure x).real {n} := measureReal_nonneg
    calc _ ≤ (poissonMeasure x).real {n} * (2 * (√a * √(x : ℝ))) := by gcongr
      _ = 2 * ((poissonMeasure x).real {n} * √(x : ℝ)) * √a := by ring
      _ ≤ _ := by gcongr
  · have h2 : √v ≤ 2 * √a := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
      rw [mul_pow, Real.sq_sqrt ha.le]
      nlinarith
    have h1 : (poissonMeasure x).real {n} ≤ 1 := measureReal_le_one
    have h3 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    calc _ ≤ 1 * (2 * √a) := by gcongr
      _ ≤ _ := by nlinarith

end TetrominoDeposition.Mix
