/-
Le Chen. Plain spatial bound: going down the ages while the slope rises.
Book, Chapter 19, L:mix-cover (chain of E:mix-19), on one realization.
-/
module

public import TetrominoDeposition.Mix.PlainSpace.Level

@[expose] public section

open Set

namespace TetrominoDeposition.Mix.PlainSpace

open Graphical Cell
open Ages (Diagram)

/-- Increments that are ordered bond by bond are ordered. -/
lemma sum_bonds {F G : ℤ → ℝ} (x : ℤ) (n : ℕ)
    (h : ∀ b, x ≤ b → b < x + n → F (b + 1) - F b ≤ G (b + 1) - G b) :
    F (x + n) - F x ≤ G (x + n) - G x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := ih fun b hb hb' => h b hb (by push_cast; omega)
    have h₂ := h (x + n) (by omega) (by push_cast; omega)
    have e : x + ((n + 1 : ℕ) : ℤ) = x + n + 1 := by push_cast; ring
    rw [e]
    linarith

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}

/-- **The chain.** The ages `a j` rise to `t` while the slopes `σ j` fall. All increments on the
bonds within `m` of `i` are ordered along the chain, for both signs, and the straight scores at the
first age are within `r` of constants. Then the flat heights differ by at most `σ 0 * m + 2 r`. -/
theorem flat_chain (hn : good (X.N ω)) {t : ℝ} {a σ : ℕ → ℝ} (hσ : ∀ j, 0 ≤ σ j) {J : ℕ}
    (hJ : a J = t) {i : ℤ} {m : ℕ}
    (up : ∀ j < J, ∀ b ∈ Finset.Ico (i - m) (i + m),
      rise X t (a (j + 1)) (σ (j + 1)) b ω ≤ rise X t (a j) (σ j) b ω)
    (dn : ∀ j < J, ∀ b ∈ Finset.Ico (i - m) (i + m),
      rise X t (a j) (-σ j) b ω ≤ rise X t (a (j + 1)) (-σ (j + 1)) b ω)
    {μ ν r : ℝ}
    (s₁ : ∀ y ∈ Finset.Icc (i - m) (i + m), |X.score (t - a 0) (a 0) (σ 0) y ω - μ| ≤ r)
    (s₂ : ∀ y ∈ Finset.Icc (i - m) (i + m), |X.score (t - a 0) (a 0) (-σ 0) y ω - ν| ≤ r)
    {j : ℤ} (hj : |j - i| ≤ m) :
    |X.score 0 t 0 j ω - X.score 0 t 0 i ω| ≤ σ 0 * m + 2 * r := by
  have flat : ∀ y, height X t t 0 y ω = X.score 0 t 0 y ω := fun y => by
    simp only [height, sub_self, zero_mul, add_zero]
  have hi : ∀ b ∈ Finset.Ico (i - m) (i + m), rise X t t 0 b ω ≤ rise X t (a 0) (σ 0) b ω := by
    intro b hb
    have key : ∀ k ≤ J, rise X t (a k) (σ k) b ω ≤ rise X t (a 0) (σ 0) b ω := by
      intro k
      induction k with
      | zero => exact fun _ => le_rfl
      | succ k ih => exact fun hk => (up k (by omega) b hb).trans (ih (by omega))
    have h := rise_mono hn t t (hσ J) b
    have h' := key J le_rfl
    rw [hJ] at h'
    exact h.trans h'
  have lo : ∀ b ∈ Finset.Ico (i - m) (i + m), rise X t (a 0) (-σ 0) b ω ≤ rise X t t 0 b ω := by
    intro b hb
    have key : ∀ k ≤ J, rise X t (a 0) (-σ 0) b ω ≤ rise X t (a k) (-σ k) b ω := by
      intro k
      induction k with
      | zero => exact fun _ => le_rfl
      | succ k ih => exact fun hk => (ih (by omega)).trans (dn k (by omega) b hb)
    have h := rise_mono hn t t (neg_nonpos.2 (hσ J)) b
    have h' := key J le_rfl
    rw [hJ] at h'
    exact h'.trans h
  -- two sites of the interval
  have pair : ∀ (x : ℤ) (n : ℕ), i - m ≤ x → x + n ≤ i + m → n ≤ m →
      |X.score 0 t 0 (x + n) ω - X.score 0 t 0 x ω| ≤ σ 0 * m + 2 * r := by
    intro x n hx hy hnm
    have g₁ := sum_bonds (F := fun y => height X t t 0 y ω)
      (G := fun y => height X t (a 0) (σ 0) y ω) x n fun b hb hb' =>
        hi b (Finset.mem_Ico.2 ⟨by omega,by omega⟩)
    have g₂ := sum_bonds (F := fun y => height X t (a 0) (-σ 0) y ω)
      (G := fun y => height X t t 0 y ω) x n fun b hb hb' =>
        lo b (Finset.mem_Ico.2 ⟨by omega,by omega⟩)
    simp only [flat] at g₁ g₂
    simp only [height] at g₁ g₂
    push_cast at g₁ g₂
    have mx : x ∈ Finset.Icc (i - m) (i + m) := Finset.mem_Icc.2 ⟨by omega,by omega⟩
    have my : x + n ∈ Finset.Icc (i - m) (i + m) := Finset.mem_Icc.2 ⟨by omega,by omega⟩
    have a₁ := abs_le.1 (s₁ _ mx)
    have a₂ := abs_le.1 (s₁ _ my)
    have a₃ := abs_le.1 (s₂ _ mx)
    have a₄ := abs_le.1 (s₂ _ my)
    have hσn : σ 0 * n ≤ σ 0 * m := mul_le_mul_of_nonneg_left (by exact_mod_cast hnm) (hσ 0)
    rw [abs_le]
    constructor <;> linarith
  have hj' := abs_le.1 hj
  rcases le_total i j with h | h
  · obtain ⟨n,hn'⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h)
    have e : j = i + n := by omega
    rw [e]
    exact pair i n (by omega) (by omega) (by omega)
  · obtain ⟨n,hn'⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h)
    have e : i = j + n := by omega
    rw [abs_sub_comm]
    have := pair j n (by omega) (by omega) (by omega)
    rwa [← e] at this

end TetrominoDeposition.Mix.PlainSpace
