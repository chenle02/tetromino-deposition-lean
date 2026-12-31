/-
Le Chen. Step B closed: the choice of the scores. At a tie, N scores of which the higher
one is taken ⌈N(μ − lo)/(hi − lo)⌉ times have a sum in [Nμ, Nμ + M], and the product of their
weights is bounded below by the N-th power of the largest tilted weight. With the lower bound
of the largest tilted weight at the gains 1.002 b and 2 this gives N scores of mean at least
(v + b) m. Real analysis only. In place, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerReturnTie
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell

namespace Return

/-- N scores, each lo or hi, with the sum in [Nμ, Nμ + (hi − lo)]. -/
lemma mix_exists {lo hi μ : ℝ} (hlo : lo < μ) (hhi : μ ≤ hi) (N : ℕ) :
    ∃ c : Fin N → Bool, N * μ ≤ ∑ j, (if c j then hi else lo) ∧
      ∑ j, (if c j then hi else lo) ≤ N * μ + (hi - lo) := by
  have hd : 0 < hi - lo := by linarith
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  obtain ⟨x,hx⟩ : ∃ x, x = N * (μ - lo) / (hi - lo) := ⟨_,rfl⟩
  have hx0 : 0 ≤ x := hx ▸ div_nonneg (mul_nonneg hN (by linarith)) hd.le
  have hxd : x * (hi - lo) = N * (μ - lo) := by rw [hx]; field_simp
  have hxN : x ≤ N := by
    rw [hx, div_le_iff₀ hd]
    exact mul_le_mul_of_nonneg_left (by linarith) hN
  have hkN : ⌈x⌉₊ ≤ N := Nat.ceil_le.2 hxN
  have hsum : ∑ j : Fin N, (if decide ((j:ℕ) < ⌈x⌉₊) then hi else lo) =
      N * lo + ⌈x⌉₊ * (hi - lo) := by
    have e : ∀ j : Fin N, (if decide ((j:ℕ) < ⌈x⌉₊) then hi else lo) =
        lo + (if (j:ℕ) < ⌈x⌉₊ then hi - lo else 0) := fun j => by
      by_cases h : (j:ℕ) < ⌈x⌉₊ <;> simp [h]
    simp_rw [e]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Fin.sum_univ_eq_sum_range (fun j => if j < ⌈x⌉₊ then hi - lo else 0) N,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 3
    have : (Finset.range N).filter (fun j => j < ⌈x⌉₊) = Finset.range ⌈x⌉₊ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [this, Finset.card_range]
  refine ⟨fun j => decide ((j:ℕ) < ⌈x⌉₊),?_,?_⟩
  · rw [hsum]
    have := mul_le_mul_of_nonneg_right (Nat.le_ceil x) hd.le
    linarith
  · rw [hsum]
    have := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hx0).le hd.le
    linarith

/-- N tops with a small sum: the product of the weights against the N-th power of
any tilted weight. -/
lemma tops_prod {M N : ℕ} {p : ℕ → ℝ} (hp : ∀ z, 0 ≤ p z) {θ S : ℝ} {s : Fin N → ℕ}
    (hs : ∀ j, Tops M p θ (s j)) (hS : θ * ∑ j, (s j : ℝ) ≤ θ * S) {z : ℕ} (hz : z ≤ M) :
    (p z * Real.exp (θ * z))^N * Real.exp (-(θ * S)) ≤ ∏ j, p (s j) := by
  have a : (p z * Real.exp (θ * z))^N ≤ ∏ j, (p (s j) * Real.exp (θ * s j)) := by
    calc (p z * Real.exp (θ * z))^N = ∏ _j : Fin N, (p z * Real.exp (θ * z)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (hp z) (Real.exp_pos _).le)
          fun j _ => (hs j).2.2 z hz
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum] at a
  calc (p z * Real.exp (θ * z))^N * Real.exp (-(θ * S))
      ≤ ((∏ j, p (s j)) * Real.exp (θ * ∑ j, (s j : ℝ))) * Real.exp (-(θ * S)) :=
        mul_le_mul_of_nonneg_right a (Real.exp_pos _).le
    _ = (∏ j, p (s j)) * Real.exp (θ * ∑ j, (s j : ℝ) + -(θ * S)) := by
        rw [mul_assoc, ← Real.exp_add]
    _ ≤ (∏ j, p (s j)) * 1 := mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.2 (by linarith)) (Finset.prod_nonneg fun j _ => hp _)
    _ = _ := mul_one _

/-- One θ for all N: N scores of positive weight with sum at least Nμ, whose
weights multiply to at least the N-th power of any tilted weight at θ, up to the
factor exp(−θ(Nμ + M)). -/
theorem scores_exist {M : ℕ} {p : ℕ → ℝ} (hp : ∀ z, 0 ≤ p z) (hp1 : ∀ z, p z ≤ 1) {μ t : ℝ}
    (ht : 0 ≤ t) (hz : ∃ z ≤ M, Real.exp (t * μ) < p z * Real.exp (t * z)) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ t ∧ ∀ N : ℕ, ∃ s : Fin N → ℕ, (∀ j, s j ≤ M ∧ 0 < p (s j)) ∧
      N * μ ≤ ∑ j, (s j : ℝ) ∧
      ∀ z ≤ M, (p z * Real.exp (θ * z))^N * Real.exp (-(θ * (N * μ + M))) ≤ ∏ j, p (s j) := by
  obtain ⟨θ,h0,h1,hi,hhi,thi,h⟩ := tie_exists hp hp1 ht hz
  refine ⟨θ,h0,h1,fun N => ?_⟩
  rcases h with rfl | ⟨lo,hlo,tlo⟩
  · refine ⟨fun _ => hi,fun _ => ⟨thi.1,thi.2.1⟩,?_,fun z hzM =>
      tops_prod hp (fun _ => thi) (by simp) hzM⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg N)
  · obtain ⟨c,h₁,h₂⟩ := mix_exists hlo hhi N
    have e : ∑ j, (((if c j then hi else lo : ℕ)) : ℝ) = ∑ j, (if c j then (hi:ℝ) else lo) :=
      Finset.sum_congr rfl fun j _ => by split_ifs <;> rfl
    have tops : ∀ j, Tops M p θ (if c j then hi else lo) := fun j => by
      split_ifs
      · exact thi
      · exact tlo
    refine ⟨fun j => if c j then hi else lo,fun j => ⟨(tops j).1,(tops j).2.1⟩,by rw [e]; exact h₁,
      fun z hzM => tops_prod hp tops (mul_le_mul_of_nonneg_left ?_ h0) hzM⟩
    rw [e]
    have : (hi:ℝ) ≤ M := by exact_mod_cast thi.1
    linarith [(Nat.cast_nonneg lo : (0:ℝ) ≤ lo)]

/-- Step B. The weights p of the scores 0, …, M over m units have, at every θ up
to t, a tilted weight at least exp(m(θ(v + y) − J) − E) for the gains y = 1.002 b
(cost J₁) and y = 2 (cost J₂). Then for every N at least 1000 M/(b m) there are N
scores of positive weight with mean at least (v + b) m and with weights that
multiply to at least exp(−N(m J₁ + E)). -/
theorem scores_chosen {M m : ℕ} {p : ℕ → ℝ} (hp : ∀ z, 0 ≤ p z) (hp1 : ∀ z, p z ≤ 1)
    {v b t E J₁ J₂ : ℝ} (hb : 0 < b) (hb1 : b ≤ 1/2) (hm : 1 ≤ m) (hE : E ≤ m)
    (hJ : 0 ≤ J₂) (ht : J₂ + 2 ≤ t)
    (h₁ : ∀ θ : ℝ, 0 ≤ θ → θ ≤ t → ∃ z ≤ M,
      Real.exp (m * (θ * (v + 1.002*b) - J₁) - E) ≤ p z * Real.exp (θ * z))
    (h₂ : ∃ z ≤ M, Real.exp (m * (t * (v + 2) - J₂) - E) ≤ p z * Real.exp (t * z)) :
    ∀ N : ℕ, 1000 * (M:ℝ) ≤ b * m * N → ∃ s : Fin N → ℕ, (∀ j, s j ≤ M ∧ 0 < p (s j)) ∧
      N * ((v + b) * m) ≤ ∑ j, (s j : ℝ) ∧
      Real.exp (-(N * (m * J₁ + E))) ≤ ∏ j, p (s j) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  have ht0 : 0 ≤ t := by linarith
  obtain ⟨z₂,hz₂,k₂⟩ := h₂
  obtain ⟨θ,h0,h1,hs⟩ := scores_exist (μ := (v + 1.001*b) * m) hp hp1 ht0
    ⟨z₂,hz₂,lt_of_lt_of_le (Real.exp_lt_exp.2 (by
      have a : (J₂ + 2) * m ≤ t * m := mul_le_mul_of_nonneg_right ht hm0.le
      have c : t * m * 1 ≤ t * m * (2 - 1.001*b) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith)) k₂⟩
  intro N hN
  obtain ⟨s,hs₁,hs₂,hs₃⟩ := hs N
  obtain ⟨z,hzM,hz⟩ := h₁ θ h0 h1
  refine ⟨s,hs₁,le_trans ?_ hs₂,le_trans ?_ (hs₃ z hzM)⟩
  · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hm0.le) (Nat.cast_nonneg N)
    linarith
  · calc Real.exp (-(N * (m * J₁ + E)))
        ≤ Real.exp (N * (m * (θ * (v + 1.002*b) - J₁) - E) +
            -(θ * (N * ((v + 1.001*b) * m) + M))) := by
          refine Real.exp_le_exp.2 ?_
          have := mul_le_mul_of_nonneg_left hN h0
          linarith
      _ = (Real.exp (m * (θ * (v + 1.002*b) - J₁) - E))^N *
            Real.exp (-(θ * (N * ((v + 1.001*b) * m) + M))) := by
          rw [Real.exp_add, Real.exp_natCast_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Real.exp_pos _).le hz N) (Real.exp_pos _).le

end Return

end TetrominoDeposition.Cell
