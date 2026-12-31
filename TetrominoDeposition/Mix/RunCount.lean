/-
Le Chen. The number of runs of stays with given counts, and its change when each site loses k
stays. Scores depend on a run only through its counts, so no map between words is needed. Used
for Chapter 14.
-/
module

public import TetrominoDeposition.Mix.SlabCount
public import TetrominoDeposition.Mix.SlabRatio
public import Mathlib.Data.Nat.Factorial.BigOperators

@[expose] public section
noncomputable section

open Finset

namespace TetrominoDeposition.Mix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N k : ℕ} {ν : ℝ}

/-- The number of words of length N with n i letters i for every i. -/
def arrange (N : ℕ) (n : ι → ℕ) : ℕ :=
  (univ.filter fun f : Fin N → ι => ∀ i, tally f i = n i).card

omit [Fintype ι] in
lemma tally_cons (a : ι) (f : Fin N → ι) (i : ι) :
    tally (Fin.cons a f : Fin (N+1) → ι) i = tally f i + if a = i then 1 else 0 := by
  unfold tally
  simp only [card_filter,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  exact Nat.add_comm _ _

lemma arrange_succ (n : ι → ℕ) :
    arrange (N+1) n = ∑ a, if n a = 0 then 0 else arrange N (Function.update n a (n a - 1)) := by
  have h₁ : arrange (N+1) n = ∑ a : ι, (univ.filter fun f : Fin N → ι =>
      ∀ i, tally (Fin.cons a f : Fin (N+1) → ι) i = n i).card := by
    unfold arrange
    simp only [card_filter]
    rw [← (Fin.consEquiv fun _ : Fin (N+1) => ι).sum_comp,Fintype.sum_prod_type]
    rfl
  rw [h₁]
  refine sum_congr rfl fun a _ => ?_
  split_ifs with ha
  · rw [card_eq_zero,filter_eq_empty_iff]
    intro f _ h
    have := h a
    rw [tally_cons,ite_eq_left rfl,ha] at this
    omega
  · unfold arrange
    congr 1
    ext f
    simp only [mem_filter,mem_univ,true_and]
    refine forall_congr' fun i => ?_
    rw [tally_cons]
    by_cases hi : i = a
    · subst i
      simp only [ite_true,Function.update_self]
      omega
    · simp [Function.update_of_ne hi,Ne.symm hi]

/-- The multinomial count. -/
theorem arrange_fact (n : ι → ℕ) (h : ∑ i, n i = N) :
    arrange N n * ∏ i, (n i).factorial = N.factorial := by
  induction N generalizing n with
  | zero =>
    have hz : ∀ i, n i = 0 := fun i => (sum_eq_zero_iff.1 h) i (mem_univ _)
    have : (univ.filter fun f : Fin 0 → ι => ∀ i, tally f i = n i) = univ := by
      refine filter_true_of_mem fun f _ i => ?_
      rw [hz i]
      simp [tally]
    rw [arrange,this]
    simp [hz]
  | succ N ih =>
    have one (a : ι) : (if n a = 0 then 0 else arrange N (Function.update n a (n a - 1))) *
        ∏ i, (n i).factorial = n a * N.factorial := by
      split_ifs with ha
      · simp [ha]
      have hs : ∑ i, Function.update n a (n a - 1) i = N := by
        rw [sum_update_of_mem (mem_univ a)]
        have := add_sum_erase univ n (mem_univ a)
        rw [← sdiff_singleton_eq_erase] at this
        omega
      have hp : ∏ i, (n i).factorial =
          n a * ∏ i, (Function.update n a (n a - 1) i).factorial := by
        rw [← mul_prod_erase univ _ (mem_univ a),
          ← mul_prod_erase univ (fun i => (Function.update n a (n a - 1) i).factorial)
            (mem_univ a),Function.update_self,← mul_assoc,Nat.mul_factorial_pred ha]
        congr 1
        refine prod_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (ne_of_mem_erase hi)]
      rw [hp,← ih _ hs]
      ring
    rw [arrange_succ,sum_mul,sum_congr rfl fun a _ => one a,← sum_mul,h,Nat.factorial_succ]

/-- Deleting k layers from a run with nearly equal counts costs a bounded factor. -/
theorem layer_count (n : ι → ℕ) (h : ∑ i, n i = N) (hν : 0 < ν)
    (hs : (N:ℝ) = Fintype.card ι * ν) (hn : ∀ i, 3/4*ν ≤ n i) (hk : (k:ℝ) ≤ ν/4) :
    Real.exp (-(4*k*runSpread n ν/ν^2)) * arrange N n ≤
      (Fintype.card ι:ℝ)^(Fintype.card ι*k) *
        arrange (N - Fintype.card ι*k) (fun i => n i - k) := by
  have hkn (i : ι) : k ≤ n i := by
    have : (k:ℝ) ≤ n i := by linarith [hn i]
    exact_mod_cast this
  have hsum : ∑ i, (n i - k) = N - Fintype.card ι*k := by
    rw [sum_tsub_distrib _ fun i _ => hkn i,h]
    simp
  have hle : Fintype.card ι*k ≤ N := by
    rw [← h]
    simpa using sum_le_sum fun i (_ : i ∈ univ) => hkn i
  have h₁ := arrange_fact n h
  have h₂ := arrange_fact (fun i => n i - k) hsum
  have h₃ : ∏ i, (n i).factorial = (∏ i, (n i - k).factorial) * ∏ i, (n i).descFactorial k := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => (Nat.factorial_mul_descFactorial (hkn i)).symm
  have h₄ := Nat.factorial_mul_descFactorial hle
  have key : arrange N n * ∏ i, (n i).descFactorial k =
      arrange (N - Fintype.card ι*k) (fun i => n i - k) *
        N.descFactorial (Fintype.card ι*k) := by
    refine Nat.eq_of_mul_eq_mul_left
      (prod_pos fun i (_ : i ∈ (univ : Finset ι)) => (n i - k).factorial_pos) ?_
    calc _ = arrange N n * ((∏ i, (n i - k).factorial) * ∏ i, (n i).descFactorial k) := by ring
      _ = (arrange (N - Fintype.card ι*k) (fun i => n i - k) * ∏ i, (n i - k).factorial) *
            N.descFactorial (Fintype.card ι*k) := by rw [← h₃,h₁,h₂,h₄]
      _ = _ := by ring
  have hr := run_ratio n hν (by rw [← hs,← h]; push_cast; rfl) hn hk
  rw [h] at hr
  have hd : (0:ℝ) < ∏ i, ((n i).descFactorial k : ℝ) :=
    prod_pos fun i _ => by exact_mod_cast Nat.descFactorial_pos.2 (hkn i)
  have key' : (arrange N n : ℝ) * ∏ i, ((n i).descFactorial k : ℝ) =
      arrange (N - Fintype.card ι*k) (fun i => n i - k) *
        (N.descFactorial (Fintype.card ι*k) : ℝ) := by exact_mod_cast key
  refine le_of_mul_le_mul_right ?_ hd
  rw [mul_assoc,key']
  have := mul_le_mul_of_nonneg_left hr
    (Nat.cast_nonneg (arrange (N - Fintype.card ι*k) (fun i => n i - k)) : (0:ℝ) ≤ _)
  linarith

end TetrominoDeposition.Mix
