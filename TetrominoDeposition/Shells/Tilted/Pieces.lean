/-
Le Chen. The largest elementary cost of a path cut into m intervals. Deterministic: both
cost bounds are assumed on every block of intervals. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Tilted.Contraction
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Tilted

open Variables (Scales)
open TetrominoDeposition.Shells.Dual

variable {S : Scales} {v : ℝ → ℝ}

/-- The total of the n terms from a on. -/
def block (c : ℕ → ℝ) (a n : ℕ) : ℝ := ∑ i ∈ Finset.range n, c (a+i)

lemma block_add (c : ℕ → ℝ) (a n k : ℕ) :
    block c a (n+k) = block c a n + block c (a+n) k := by
  simp only [block,Finset.sum_range_add,add_assoc]

lemma block_one (c : ℕ → ℝ) (a : ℕ) : block c a 1 = c a := by simp [block]

lemma block_nil (c : ℕ → ℝ) (a : ℕ) : block c a 0 = 0 := by simp [block]

/-- A power of a number below one is a negative power of m. -/
lemma log_power {τ : ℝ} (hτ : 0 < τ) (hτ' : τ < 1) {N : ℕ} (hN : 1 < N) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ m : ℕ, 0 < m → τ^(Nat.log N m) ≤ τ⁻¹*(m:ℝ)^(-θ) := by
  have hN' : (1:ℝ) < N := by exact_mod_cast hN
  have hN₀ : (0:ℝ) < N := by linarith
  refine ⟨Real.logb N τ⁻¹,Real.logb_pos hN' ((one_lt_inv₀ hτ).mpr hτ'),fun m hm => ?_⟩
  have hm₀ : (0:ℝ) < m := by exact_mod_cast hm
  have h₁ : (m:ℝ) ≤ (N:ℝ)^(Nat.log N m+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self hN m).le
  have h₂ : (m:ℝ)^(Real.logb N τ⁻¹) ≤ (τ⁻¹)^(Nat.log N m+1) := by
    refine (Real.rpow_le_rpow hm₀.le h₁
      (Real.logb_pos hN' ((one_lt_inv₀ hτ).mpr hτ')).le).trans (le_of_eq ?_)
    rw [← Real.rpow_natCast,← Real.rpow_mul hN₀.le,mul_comm,Real.rpow_mul hN₀.le,
      Real.rpow_logb hN₀ hN'.ne' (inv_pos.mpr hτ),Real.rpow_natCast]
  rw [Real.rpow_neg hm₀.le,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos hm₀ _)]
  calc _ ≤ τ^(Nat.log N m)*(τ⁻¹)^(Nat.log N m+1) :=
        mul_le_mul_of_nonneg_left h₂ (pow_pos hτ _).le
    _ = τ⁻¹ := by rw [pow_succ,← mul_assoc,← mul_pow,mul_inv_cancel₀ hτ.ne',one_pow,one_mul]

/-- The first bound. Here T bounds the total cost and E the error on all blocks. -/
lemma largest_piece (h : Standing S v) {c₀ C₀ : ℝ} (hc : 0 < c₀) (hC : 0 < C₀) :
    ∃ q₀ G θ : ℝ, 0 < q₀ ∧ 0 < G ∧ 0 < θ ∧
      ∀ (m : ℕ) (r E T : ℝ) (c d : ℕ → ℝ), 0 < r → 0 ≤ E → 0 ≤ T →
        (∀ a n, a+n ≤ m → |block d a n| ≤ q₀*(n*r)) →
        (∀ a n, a+n ≤ m → c₀*part v (n*r) (block d a n) - E ≤ block c a n) →
        (∀ a n, a+n ≤ m → block c a n ≤ C₀*part v (n*r) (block d a n) + E) →
        block c 0 m ≤ T → ∀ i < m, c i ≤ G*((m:ℝ)^(-θ)*T + E) := by
  obtain ⟨q₁,-,hq₁,-,hn,-⟩ := three_parts h
  obtain ⟨q₂,K,τ,D,hq₂,hK,hτ,hτ',hD,hcon⟩ := contraction h hc hC
  let N := ⌈K⌉₊+1
  have hKN : K ≤ N := (Nat.le_ceil K).trans (by simp [N])
  have hN : 1 < N := Nat.succ_lt_succ (Nat.ceil_pos.mpr (by linarith))
  let σ := max τ (1/2)
  have hσ : 0 < σ := lt_max_of_lt_right (by norm_num)
  have hσ' : σ < 1 := max_lt hτ' (by norm_num)
  obtain ⟨θ,hθ,hpow⟩ := log_power hσ hσ' hN
  have h₁ : 0 < 1-τ := by linarith
  refine ⟨min q₁ q₂,max σ⁻¹ (2+D/(1-τ)),θ,lt_min hq₁ hq₂,
    lt_max_of_lt_left (inv_pos.mpr hσ),hθ,?_⟩
  intro m r E T c d hr hE hT hw hl hu htot i hi
  have hm : 0 < m := by omega
  have hw₁ : ∀ a n, a+n ≤ m → |block d a n| ≤ q₁*(n*r) := fun a n han =>
    (hw a n han).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have hw₂ : ∀ a n, a+n ≤ m → |block d a n| ≤ q₂*(n*r) := fun a n han =>
    (hw a n han).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  have hlow : ∀ a n, a+n ≤ m → -E ≤ block c a n := fun a n han => by
    have h₂ := mul_nonneg hc.le (hn (n*r) _ (by positivity) (hw₁ a n han))
    linarith [hl a n han]
  -- one enlargement
  have grow : ∀ a n y z : ℕ, 0 < n → K*n ≤ (y+n+z:ℕ) → a+(y+n+z) ≤ m →
      block c (a+y) n ≤ τ*block c a (y+n+z)+D*E := by
    intro a n y z hn₀ hKn ham
    have hn' : (0:ℝ) < n := by exact_mod_cast hn₀
    have e : ∀ c : ℕ → ℝ, block c a (y+n+z) =
        block c (a+y) n+block c a y+block c (a+y+n) z := fun c => by
      rw [block_add,block_add,← add_assoc]
      ring
    have e' : ((y+n+z:ℕ):ℝ)*r = n*r+y*r+z*r := by push_cast; ring
    have hu' := hu a (y+n+z) ham
    rw [e d,e',e c] at hu'
    rw [e c]
    refine hcon (n*r) (y*r) (z*r) _ _ _ _ _ _ E (by positivity) (by positivity) (by positivity)
      ?_ (hw₂ _ _ (by omega)) (hw₂ _ _ (by omega)) (hw₂ _ _ (by omega)) hE
      (hl _ _ (by omega)) (hl _ _ (by omega)) (hl _ _ (by omega)) hu'
    rw [← e',← mul_assoc]
    exact mul_le_mul_of_nonneg_right hKn hr.le
  let n := Nat.log N m
  have hnm : N^n ≤ m := Nat.pow_log_le_self N hm.ne'
  let s : ℕ → ℕ := fun j => min i (m-N^j)
  have hstep : ∀ j < n, block c (s j) (N^j) ≤ τ*block c (s (j+1)) (N^(j+1))+D*E := by
    intro j hj
    have hle : N^(j+1) ≤ m := (Nat.pow_le_pow_right (by omega) hj).trans hnm
    have hNj : 0 < N^j := pow_pos (by omega) j
    have hlt : N^j ≤ N^(j+1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ j)
    have h₂ : s (j+1) ≤ s j := by simp only [s]; omega
    have h₃ : s j+N^j ≤ s (j+1)+N^(j+1) := by simp only [s]; omega
    have h₄ : s (j+1)+N^(j+1) ≤ m := by simp only [s]; omega
    have e : (s j-s (j+1))+N^j+(s (j+1)+N^(j+1)-(s j+N^j)) = N^(j+1) := by omega
    have := grow (s (j+1)) (N^j) (s j-s (j+1)) (s (j+1)+N^(j+1)-(s j+N^j)) hNj (by
      rw [e,pow_succ]
      push_cast
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hKN (by positivity)) (by rw [e]; exact h₄)
    rwa [e,Nat.add_sub_cancel' h₂] at this
  have hen := enlarge (P := fun j => block c (s j) (N^j)) hτ hτ' (by positivity) hstep
  have e₀ : block c (s 0) (N^0) = c i := by
    have : s 0 = i := by simp only [s,pow_zero]; omega
    rw [this,pow_zero,block_one]
  have hlast : block c (s n) (N^n) ≤ T+2*E := by
    have h₂ : s n+N^n ≤ m := by simp only [s]; omega
    have e : block c 0 m = block c 0 (s n)+block c (s n) (N^n)+
        block c (s n+N^n) (m-(s n+N^n)) := by
      conv_lhs => rw [show m = s n+N^n+(m-(s n+N^n)) by omega]
      rw [block_add,block_add,zero_add,zero_add]
    have a₁ := hlow 0 (s n) (by omega)
    have a₂ := hlow (s n+N^n) (m-(s n+N^n)) (by omega)
    linarith
  change block c (s 0) (N^0) ≤ τ^n*block c (s n) (N^n)+_ at hen
  rw [e₀] at hen
  have hpn : τ^n ≤ 1 := pow_le_one₀ hτ hτ'.le
  have hτσ : τ^n ≤ σ⁻¹*(m:ℝ)^(-θ) :=
    (pow_le_pow_left₀ hτ (le_max_left _ _) n).trans (hpow m hm)
  have hmθ : 0 ≤ (m:ℝ)^(-θ) := by positivity
  calc c i ≤ τ^n*(T+2*E)+D*E/(1-τ) :=
        hen.trans (add_le_add_left (mul_le_mul_of_nonneg_left hlast (pow_nonneg hτ n)) _)
    _ = τ^n*T+τ^n*(2*E)+D/(1-τ)*E := by ring
    _ ≤ σ⁻¹*(m:ℝ)^(-θ)*T+1*(2*E)+D/(1-τ)*E := by gcongr
    _ = σ⁻¹*((m:ℝ)^(-θ)*T)+(2+D/(1-τ))*E := by ring
    _ ≤ max σ⁻¹ (2+D/(1-τ))*((m:ℝ)^(-θ)*T)+max σ⁻¹ (2+D/(1-τ))*E := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = _ := by ring

/-- The second bound. -/
lemma positive_total {c : ℕ → ℝ} {m : ℕ} {T e : ℝ} (he : 0 ≤ e) (hl : ∀ i < m, -e ≤ c i)
    (hT : block c 0 m ≤ T) : ∑ i ∈ Finset.range m, max 0 (c i) ≤ T+m*e := by
  have h₁ : ∀ i ∈ Finset.range m, max 0 (c i) ≤ c i+e := fun i hi =>
    max_le (by linarith [hl i (Finset.mem_range.mp hi)]) (by linarith)
  refine (Finset.sum_le_sum h₁).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  simp only [block,zero_add] at hT
  linarith

/-- The squares of the decreases, from the largest cost and the total. -/
lemma decrease_squares {c x : ℕ → ℝ} {m : ℕ} {T e L A : ℝ} (hA : 0 ≤ A) (he : 0 ≤ e)
    (hL : 0 ≤ L) (hl : ∀ i < m, -e ≤ c i) (hT : block c 0 m ≤ T) (hc : ∀ i < m, c i ≤ L)
    (hx : ∀ i < m, x i ≤ A*(max 0 (c i)+e)) :
    ∑ i ∈ Finset.range m, max 0 (x i)^2 ≤ 2*A^2*(L*(T+m*e)+m*e^2) := by
  have h₁ : ∀ i ∈ Finset.range m, max 0 (x i)^2 ≤ 2*A^2*(L*max 0 (c i)+e^2) := fun i hi => by
    have hi := Finset.mem_range.mp hi
    set p := max 0 (c i)
    have hp : 0 ≤ p := le_max_left _ _
    have hpL : p ≤ L := max_le hL (hc i hi)
    have h₂ : max 0 (x i) ≤ A*(p+e) := max_le (by positivity) (hx i hi)
    have h₃ : (p+e)^2 ≤ 2*(L*p+e^2) := by nlinarith [sq_nonneg (p-e),mul_le_mul_of_nonneg_right hpL hp]
    calc _ ≤ (A*(p+e))^2 := pow_le_pow_left₀ (le_max_left _ _) h₂ 2
      _ = A^2*(p+e)^2 := by ring
      _ ≤ A^2*(2*(L*p+e^2)) := mul_le_mul_of_nonneg_left h₃ (sq_nonneg A)
      _ = _ := by ring
  refine (Finset.sum_le_sum h₁).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul]
  gcongr
  exact positive_total he hl hT

end TetrominoDeposition.Shells.Tilted
