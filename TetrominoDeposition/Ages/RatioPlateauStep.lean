/-
Le Chen. A small drop among finitely many geometric scales. Book, Chapter 14.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages.Diagram

/-- Telescoping needs only the initial and terminal bounds. In particular,
there is no integrality condition on the ratio of consecutive scales. -/
lemma ratio_plateau_drop {ε : ℝ} {N : ℕ} (e : ℕ → ℝ)
    (hn : 0 ≤ e N) (he : e 0 < N*ε) :
    ∃ j : ℕ, j < N ∧ e j ≤ e (j+1)+ε := by
  by_contra! h
  have hl (n : ℕ) (hn : n ≤ N) : e n+n*ε ≤ e 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hs := h n hn
      rw [Nat.cast_succ]
      linarith only [hs,ih (Nat.le_of_succ_le hn)]
  linarith only [hl N le_rfl,hn,he]

lemma ratio_plateau_step {K ε D : ℝ} (he : 0 < ε) (hD : 1 ≤ D) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ (f : ℝ → ℝ) {t B : ℝ}, 0 < t → 0 < B →
      (∀ s, 0 ≤ s → 0 ≤ f s) → (∀ s, 0 ≤ s → f s ≤ K*(1+s/t)*B) →
      ∃ m : ℝ, 1 ≤ m ∧ m ≤ U ∧
        f (m*t)/(m*t/t*B) ≤ f (D^4*m*t)/(D^4*m*t/t*B)+ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2*K/ε)
  have h := one_le_pow₀ (n := 4) hD
  refine ⟨(D^4)^N,one_le_pow₀ h,?_⟩
  intro f t B ht hB hn hb
  let e (j : ℕ) := f ((D^4)^j*t)/((D^4)^j*t/t*B)
  have hd := zero_lt_one.trans_le hD
  have h₀ : e 0 < N*ε := by
    have hbt := hb t ht.le
    rw [div_self ht.ne'] at hbt
    unfold e
    rw [pow_zero,one_mul,div_self ht.ne',one_mul,div_lt_iff₀ hB]
    linarith only [hbt,mul_lt_mul_of_pos_right ((div_lt_iff₀ he).mp hN) hB]
  have hn' : 0 ≤ e N := div_nonneg (hn _ (by positivity)) (by positivity)
  obtain ⟨j,hj,hl⟩ := ratio_plateau_drop e hn' h₀
  refine ⟨(D^4)^j,one_le_pow₀ h,pow_le_pow_right₀ h hj.le,?_⟩
  unfold e at hl
  rwa [pow_succ' (D^4) j] at hl

end TetrominoDeposition.Ages.Diagram
