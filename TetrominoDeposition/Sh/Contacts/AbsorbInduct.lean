/-
Le Chen. T:sh-order. Induction over the entire family of fixed durations and lists.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.Absorb

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts.Absorb

/-- The index can carry the clock space, duration and both lists.
Only the polynomial domination may have a different coefficient at
each index. All the recurrence constants precede the index. -/
lemma all_orders {ι : Type*} (F : ι → ℕ → ℝ → ℝ≥0∞)
    (zero : ∀ i x, 1 ≤ x → F i 0 x = 1)
    (mono : ∀ i j, Monotone (F i j))
    (cap : ∀ i, ∃ t : ℝ, 0 ≤ t ∧ ∀ (j : ℕ) (x : ℝ), 1 ≤ x →
      F i j x ≤ ENNReal.ofReal ((2 * x + 1) * t) ^ j)
    (step : ∀ j : ℕ, 1 ≤ j → ∃ ρcap : ℝ, 0 < ρcap ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < ρcap → ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
      ∀ ω : ℝ, 0 < ω → ω < lam / 4 →
      ∃ K A D c H : ℝ, 1 ≤ K ∧ 0 < A ∧ 0 < D ∧ 0 < c ∧ 1 ≤ H ∧
      ∀ i x, H ≤ x →
        F i j x ≤ ENNReal.ofReal (K * (1 + x)^K * Real.exp (K * x ^ (1 - lam))) *
          F i (j - 1) (K * x ^ (1 + ρ)) + Cell.FixedCount.tail (F i j) A D c (1 - ω) x) :
    ∀ j : ℕ, ∃ η C : ℝ, 0 < η ∧ η < 1 ∧ 1 ≤ C ∧
      ∀ i x, 1 ≤ x → F i j x ≤ ENNReal.ofReal (C * Real.exp (C * x ^ (1 - η))) := by
  intro j
  induction j with
  | zero =>
    refine ⟨1/2, 1, by norm_num, by norm_num, le_rfl, fun i x hx => ?_⟩
    rw [zero i x hx, one_mul, one_mul, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr (by positivity))
  | succ j ih =>
    obtain ⟨η₀, K₀, hη₀, he₀, hK₀, prev⟩ := ih
    obtain ⟨b, hb, choices⟩ := step (j + 1) (Nat.succ_pos j)
    obtain ⟨ρ, hρ, hb', powers⟩ := choose_powers hη₀ hb
    obtain ⟨lam, hl, _, recu⟩ := choices ρ hρ hb'
    obtain ⟨η, ω, hη, he, hω, hw, hw', hg⟩ := powers lam hl
    obtain ⟨K, A, D, c, H, hK, hA, hD, hc, hH, hr⟩ := recu ω hω hw'
    obtain ⟨C, hC, hu⟩ := uniform hK hK₀ hA hD hc hH hρ he₀ he hw hg
    refine ⟨η, C, hη, he, hC, fun i => ?_⟩
    obtain ⟨t, ht, hd⟩ := cap i
    exact hu (F i (j + 1)) (F i j) t (j + 1) ht (mono i (j + 1)) (hd (j + 1)) (prev i) (hr i)

end TetrominoDeposition.Sh.Contacts.Absorb
