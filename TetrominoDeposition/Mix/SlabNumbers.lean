/-
Le Chen. The numbers for the lead of the vacancy. In a word with K uniform letters for each of
L sites, o is ahead of z by w and z leads the rest with probability at least a constant over
L², if w is at most of order √(K/log L). Used for Chapter 14.
-/
module

public import TetrominoDeposition.Mix.SlabLead
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section
noncomputable section

open Finset

namespace TetrominoDeposition.Mix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n w K s : ℕ} {o z : ι} {θ : ℝ}

/-- The exponential moment of the number of letters o. -/
lemma tally_moment (n : ℕ) (o : ι) (θ : ℝ) :
    ∑ f : Fin n → ι, Real.exp (θ * tally f o) = (Fintype.card ι - 1 + Real.exp θ) ^ n := by
  have h₁ (f : Fin n → ι) :
      Real.exp (θ * tally f o) = ∏ k, if f k = o then Real.exp θ else 1 := by
    rw [prod_ite,prod_const,prod_const_one,mul_one,← Real.exp_natCast_mul,mul_comm]
    rfl
  have h₂ : ∑ i : ι, (if i = o then Real.exp θ else 1) = Fintype.card ι - 1 + Real.exp θ := by
    rw [← add_sum_erase _ _ (mem_univ o),ite_eq_left rfl,
      sum_congr rfl fun i hi => ite_eq_right (ne_of_mem_erase hi)]
    have hc : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨o⟩
    rw [sum_const,card_erase_of_mem (mem_univ o),card_univ,nsmul_eq_mul,Nat.cast_sub hc]
    push_cast
    ring
  simp_rw [h₁]
  rw [← h₂,← Fintype.prod_sum fun (_ : Fin n) i => if i = o then Real.exp θ else 1]
  simp

/-- Few words have more than K + s letters o. -/
lemma tally_tail (o : ι) (hK : 0 < K) (hs : s ≤ 2*K) :
    ((univ.filter fun f : Fin (K * Fintype.card ι) → ι => K + s < tally f o).card : ℝ) ≤
      (Fintype.card ι:ℝ) ^ (K * Fintype.card ι) * Real.exp (-((s:ℝ)^2/(4*K))) := by
  set L := Fintype.card ι with hL
  have hc : (1:ℝ) ≤ L := by exact_mod_cast Fintype.card_pos_iff.2 ⟨o⟩
  have hk : (0:ℝ) < K := by exact_mod_cast hK
  have hs' : (s:ℝ) ≤ 2*K := by exact_mod_cast hs
  let θ : ℝ := s/(2*K)
  have h0 : 0 ≤ θ := by positivity
  have h1 : θ ≤ 1 := (div_le_one (by positivity)).2 hs'
  have he : Real.exp θ ≤ 1 + θ + θ^2 := by
    have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (abs_le.2 ⟨by linarith,h1⟩))).2
    linarith
  have hm : (L - 1 + Real.exp θ) ^ (K*L) ≤ (L:ℝ)^(K*L) * Real.exp (K*(θ+θ^2)) := by
    have h₁ : (L:ℝ) - 1 + Real.exp θ ≤ L * Real.exp ((θ+θ^2)/L) := by
      have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((θ+θ^2)/L)) (by linarith : (0:ℝ) ≤ L)
      rw [mul_add,mul_div_cancel₀ _ (by linarith : (L:ℝ) ≠ 0)] at this
      linarith
    refine (pow_le_pow_left₀ (by linarith [Real.exp_pos θ]) h₁ _).trans (le_of_eq ?_)
    rw [mul_pow,← Real.exp_natCast_mul]
    congr 2
    push_cast
    field_simp
  have hs₁ : ((univ.filter fun f : Fin (K*L) → ι => K + s < tally f o).card : ℝ) *
      Real.exp (θ*(K+s)) ≤ ∑ f : Fin (K*L) → ι, Real.exp (θ * tally f o) := by
    rw [← nsmul_eq_mul]
    refine (card_nsmul_le_sum _ (fun f => Real.exp (θ * tally f o)) _ fun f hf => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le)
    have : (K:ℝ) + s ≤ tally f o := by exact_mod_cast (mem_filter.1 hf).2.le
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left this h0)
  rw [tally_moment] at hs₁
  have h₂ := hs₁.trans hm
  rw [← le_div_iff₀ (Real.exp_pos _),mul_div_assoc,← Real.exp_sub] at h₂
  refine h₂.trans (le_of_eq ?_)
  congr 2
  simp only [θ]
  field_simp
  ring

/-- The cost of w inserted letters. -/
lemma insert_ratio {L : ℕ} (hK : 0 < K) (s w : ℕ) :
    (L:ℝ)^w * ((K+s+w).choose w : ℝ) ≤
      Real.exp (w*((s+w)/K)) * ((K*L+w).choose w : ℝ) := by
  have hk : (0:ℝ) < K := by exact_mod_cast hK
  have step : ∀ j ≤ w, (L:ℝ)^j * ((K+s+1).ascFactorial j : ℝ) ≤
      Real.exp (j*((s+w)/K)) * ((K*L+1).ascFactorial j : ℝ) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have hj' : (j:ℝ) + 1 ≤ w := by exact_mod_cast hj
      have one : (L:ℝ) * (K+s+1+j) ≤ Real.exp ((s+w)/K) * (K*L+1+j) := by
        have h₁ : (L:ℝ) * (K+s+1+j) ≤ ((s+w)/K + 1) * (K*L) := by
          have : ((s+w)/K + 1) * (K*L) = (L:ℝ) * (K+s+w) := by
            field_simp
            ring
          rw [this]
          exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
        refine h₁.trans (mul_le_mul (Real.add_one_le_exp _) ?_ (by positivity)
          (Real.exp_pos _).le)
        linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
      have hh := mul_le_mul one (ih (by omega)) (by positivity) (by positivity)
      rw [Nat.ascFactorial_succ,Nat.ascFactorial_succ]
      push_cast
      rw [show ((j:ℝ)+1)*((s+w)/K) = (s+w)/K + j*((s+w)/K) by ring,Real.exp_add]
      refine le_trans (le_of_eq ?_) (hh.trans (le_of_eq ?_)) <;> ring
  have hh := step w le_rfl
  rw [Nat.ascFactorial_eq_factorial_mul_choose,Nat.ascFactorial_eq_factorial_mul_choose] at hh
  push_cast at hh
  have hf : (0:ℝ) < w.factorial := by exact_mod_cast w.factorial_pos
  refine le_of_mul_le_mul_left ?_ hf
  refine le_trans (le_of_eq ?_) (hh.trans (le_of_eq ?_)) <;> ring

/-- The share of the words where o is ahead of z by w and z leads the rest. -/
theorem ahead_share (h : z ≠ o) (hK : 0 < K) (hs : s ≤ 2*K)
    (hl : 4*K*Real.log (2*(Fintype.card ι:ℝ)^2) ≤ (s:ℝ)^2) (w : ℕ) :
    (Fintype.card ι:ℝ)^(K * Fintype.card ι + w) ≤
      2*(Fintype.card ι:ℝ)^2 * Real.exp (w*((s+w)/K)) *
        ((ahead (K * Fintype.card ι + w) w o z).card : ℝ) := by
  have hp := pair_share (n:=K * Fintype.card ι) h
  have ht := tally_tail (s:=s) o hK hs
  have hc := lead_cost (n:=K * Fintype.card ι) (w:=w) h (K+s)
  have hr := insert_ratio (L:=Fintype.card ι) hK s w
  set L := Fintype.card ι with hL
  set n := K*L with hn
  have hL1 : (1:ℝ) ≤ L := by exact_mod_cast Fintype.card_pos_iff.2 ⟨o⟩
  have hk : (0:ℝ) < K := by exact_mod_cast hK
  let F := (tops n o z).filter fun f => tally f o ≤ K+s
  have hsum : (tops n o z).card ≤ F.card +
      (univ.filter fun f : Fin n → ι => K + s < tally f o).card := by
    rw [← card_filter_add_card_filter_not (s:=tops n o z) (p:=fun f => tally f o ≤ K+s)]
    refine Nat.add_le_add_left (card_le_card fun f hf => ?_) _
    exact mem_filter.2 ⟨mem_univ _,not_le.1 (mem_filter.1 hf).2⟩
  have hp' : (L:ℝ)^n ≤ (L:ℝ)^2 * (tops n o z).card := by
    have h₁ : L^n ≤ L^2 * (tops n o z).card := hp.trans (Nat.mul_le_mul_right _ (by
      rw [pow_two]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
    exact_mod_cast h₁
  have he : Real.exp (-((s:ℝ)^2/(4*K))) ≤ 1/(2*(L:ℝ)^2) := by
    rw [one_div,← Real.exp_log (show (0:ℝ) < 2*(L:ℝ)^2 by positivity),← Real.exp_neg]
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hF : (L:ℝ)^n ≤ 2*(L:ℝ)^2 * F.card := by
    have h₁ : ((tops n o z).card : ℝ) ≤ F.card +
        ((univ.filter fun f : Fin n → ι => K + s < tally f o).card : ℝ) := by exact_mod_cast hsum
    have h₂ := h₁.trans (add_le_add le_rfl
      (ht.trans (mul_le_mul_of_nonneg_left he (by positivity))))
    have h₃ := hp'.trans (mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℝ) ≤ (L:ℝ)^2))
    have e : (L:ℝ)^2 * (F.card + (L:ℝ)^n * (1/(2*(L:ℝ)^2))) =
        (L:ℝ)^2 * F.card + (L:ℝ)^n/2 := by
      field_simp
    linarith
  have hc' : ((n+w).choose w : ℝ) * F.card ≤
      ((K+s+w).choose w : ℝ) * (ahead (n+w) w o z).card := by exact_mod_cast hc
  have hch : (0:ℝ) < ((n+w).choose w : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_left w n)
  refine le_of_mul_le_mul_left ?_ hch
  calc ((n+w).choose w : ℝ) * (L:ℝ)^(n+w)
      = (L:ℝ)^w * (((n+w).choose w : ℝ) * (L:ℝ)^n) := by rw [pow_add]; ring
    _ ≤ (L:ℝ)^w * (((n+w).choose w : ℝ) * (2*(L:ℝ)^2 * F.card)) := by gcongr
    _ = 2*(L:ℝ)^2 * ((L:ℝ)^w * (((n+w).choose w : ℝ) * F.card)) := by ring
    _ ≤ 2*(L:ℝ)^2 * ((L:ℝ)^w * (((K+s+w).choose w : ℝ) * (ahead (n+w) w o z).card)) := by gcongr
    _ = 2*(L:ℝ)^2 * (((L:ℝ)^w * ((K+s+w).choose w : ℝ)) * (ahead (n+w) w o z).card) := by ring
    _ ≤ 2*(L:ℝ)^2 * ((Real.exp (w*((s+w)/K)) * ((n+w).choose w : ℝ)) *
          (ahead (n+w) w o z).card) := by gcongr
    _ = _ := by ring

end TetrominoDeposition.Mix
