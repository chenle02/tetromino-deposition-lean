/-
Le Chen. Remove the same number of stays at every site from one run between sticky launches.
The number of words with given counts changes by a bounded factor. This replaces the normal
quantiles in Step 2 of L:power-price-clocks, Book, Chapter 14.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.BigOperators

@[expose] public section
noncomputable section

open Finset

namespace TetrominoDeposition.Mix

variable {ι : Type*} [Fintype ι] {ν : ℝ} {k : ℕ}

lemma exp_le_factor {y : ℝ} (hy : -(1/2) ≤ y) : Real.exp (y - 2*y^2) ≤ 1 + y := by
  have hp : 0 < 1 + y := by linarith
  have h₁ : y - 2*y^2 ≤ y/(1+y) := by
    rw [le_div_iff₀ hp]
    nlinarith [mul_nonneg (sq_nonneg y) (show 0 ≤ 1+2*y by linarith)]
  have h₂ := Real.add_one_le_exp (-(y/(1+y)))
  have h₃ : -(y/(1+y)) + 1 = (1+y)⁻¹ := by field_simp; ring
  rw [h₃,Real.exp_neg] at h₂
  exact (Real.exp_le_exp.mpr h₁).trans ((inv_le_inv₀ hp (Real.exp_pos _)).mp h₂)

/-- The square deviation of the counts in one run from their mean. -/
def runSpread (n : ι → ℕ) (ν : ℝ) : ℝ := ∑ i, ((n i : ℝ) - ν)^2

/-- One stay at every site, after t have been removed. -/
lemma layer_ratio (n : ι → ℕ) (hν : 0 < ν) (hs : ∑ i, (n i : ℝ) = Fintype.card ι * ν)
    (hn : ∀ i, 3/4*ν ≤ n i) {t : ℝ} (ht : t ≤ ν/4) :
    Real.exp (-(4*runSpread n ν/ν^2)) * (ν-t)^Fintype.card ι ≤ ∏ i, ((n i : ℝ) - t) := by
  have hr : 3/4*ν ≤ ν - t := by linarith
  have hr₀ : 0 < ν - t := by linarith
  let y (i : ι) : ℝ := ((n i : ℝ) - ν)/(ν-t)
  have hy (i : ι) : -(1/2) ≤ y i := by
    rw [le_div_iff₀ hr₀]
    linarith [hn i]
  have h₀ : ∑ i, y i = 0 := by
    unfold y
    rw [← Finset.sum_div,Finset.sum_sub_distrib,hs]
    simp
  have h₁ : ∑ i, 2*(y i)^2 ≤ 4*runSpread n ν/ν^2 := by
    unfold runSpread
    rw [Finset.mul_sum,Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold y
    rw [div_pow,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have h := pow_le_pow_left₀ (by positivity) hr 2
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg ((n i : ℝ) - ν))]
  calc
    _ ≤ Real.exp (∑ i, (y i - 2*(y i)^2)) * (ν-t)^Fintype.card ι := by
      gcongr
      rw [Finset.sum_sub_distrib,h₀]
      linarith
    _ = ∏ i, (Real.exp (y i - 2*(y i)^2) * (ν-t)) := by
      rw [Real.exp_sum,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]
    _ ≤ _ := by
      refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
      refine (mul_le_mul_of_nonneg_right (exp_le_factor (hy i)) hr₀.le).trans_eq ?_
      unfold y
      field_simp
      ring

/-- The number of words with counts n - k, times all insertions of k stays per site, against
the number of words with counts n. The cost is the spread of the counts in the run. -/
theorem run_ratio (n : ι → ℕ) (hν : 0 < ν) (hs : ∑ i, (n i : ℝ) = Fintype.card ι * ν)
    (hn : ∀ i, 3/4*ν ≤ n i) (hk : (k:ℝ) ≤ ν/4) :
    Real.exp (-(4*k*runSpread n ν/ν^2)) *
        ((∑ i, n i).descFactorial (Fintype.card ι*k) : ℝ) ≤
      (Fintype.card ι : ℝ)^(Fintype.card ι*k) * ∏ i, ((n i).descFactorial k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    set L := Fintype.card ι
    set N := ∑ i, n i
    have hk' : (k:ℝ) ≤ ν/4 := by push_cast at hk; linarith
    have hN : (N:ℝ) = L*ν := by unfold N; push_cast; exact hs
    have hkn (i : ι) : k ≤ n i := by
      have := hn i
      exact_mod_cast (show (k:ℝ) ≤ n i by linarith)
    have hLk : L*k ≤ N := by
      have : (L:ℝ)*k ≤ L*ν := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      rw [← hN] at this
      exact_mod_cast this
    have e₁ : (N.descFactorial (L*(k+1)) : ℝ) ≤
        (L*(ν-k))^L * N.descFactorial (L*k) := by
      have h := Nat.descFactorial_mul_descFactorial (n:=N) (show L*k ≤ L*(k+1) by gcongr; omega)
      rw [show L*(k+1)-L*k = L by rw [mul_add,mul_one]; omega] at h
      rw [← h,Nat.cast_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have h' : ((N-L*k).descFactorial L : ℝ) ≤ ((N-L*k : ℕ):ℝ)^L := by
        exact_mod_cast Nat.descFactorial_le_pow _ _
      refine h'.trans_eq ?_
      rw [Nat.cast_sub hLk,hN]
      push_cast
      ring
    have e₂ : ∏ i, ((n i).descFactorial (k+1) : ℝ) =
        (∏ i, ((n i : ℝ)-k)) * ∏ i, ((n i).descFactorial k : ℝ) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub (hkn i)]
    have e₃ : Real.exp (-(4*((k+1:ℕ):ℝ)*runSpread n ν/ν^2)) =
        Real.exp (-(4*runSpread n ν/ν^2)) * Real.exp (-(4*k*runSpread n ν/ν^2)) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    have h₁ := layer_ratio n hν hs hn hk'
    have h₂ := ih hk'
    have hνk : 0 ≤ ν-k := by linarith
    rw [e₂,e₃]
    calc
      _ ≤ (Real.exp (-(4*runSpread n ν/ν^2)) * Real.exp (-(4*k*runSpread n ν/ν^2))) *
          ((L*(ν-k))^L * N.descFactorial (L*k)) := by gcongr
      _ = (L:ℝ)^L * (Real.exp (-(4*runSpread n ν/ν^2)) * (ν-k)^L) *
          (Real.exp (-(4*k*runSpread n ν/ν^2)) * N.descFactorial (L*k)) := by
        rw [mul_pow]
        ring
      _ ≤ (L:ℝ)^L * (∏ i, ((n i : ℝ)-k)) *
          ((L:ℝ)^(L*k) * ∏ i, ((n i).descFactorial k : ℝ)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₂ (by positivity) ?_
        refine mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => ?_)
        rw [← Nat.cast_sub (hkn i)]
        exact Nat.cast_nonneg _
      _ = _ := by rw [show L*(k+1) = L + L*k by ring,pow_add]; ring

/-- Thin the layers of a run independently with probability a. All preimages of a run of v
layers together have weight 1/(1-a). -/
theorem layer_column {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (v : ℕ) (K : Finset ℕ) :
    ∑ k ∈ K, ((v+k).choose k : ℝ) * a^k * (1-a)^v ≤ 1/(1-a) := by
  have hn : ‖a‖ < 1 := by rwa [Real.norm_of_nonneg ha]
  have h := hasSum_choose_mul_geometric_of_norm_lt_one v hn
  have hp : 0 < 1-a := by linarith
  have h₁ : ∑ k ∈ K, ((k+v).choose v : ℝ) * a^k ≤ 1/(1-a)^(v+1) :=
    sum_le_hasSum K (fun k _ => by positivity) h
  rw [← Finset.sum_mul]
  have e (k : ℕ) : ((v+k).choose k : ℝ) = ((k+v).choose v : ℝ) := by
    rw [add_comm v k,Nat.choose_symm_add]
  simp only [e]
  refine (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans_eq ?_
  rw [pow_succ]
  field_simp

end TetrominoDeposition.Mix
