/-
Le Chen. The reader selects one enlargement valid at every subduration. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.LocalBudget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

variable {S : Scales} {v : ℝ → ℝ} {T A h ρ Z x C : ℝ} {j n k m N : ℕ} {I : Band}

def slow (m N : ℕ) (ρ : ℝ) := ((m*N+m*N:ℕ):ℝ)*ρ ≤ 1

def multiplier (m N : ℕ) (C Z : ℝ) :=
  Z + C*Real.log 4 + 2*(3 + ((m*N+m*N:ℕ):ℝ))

lemma multiplier_ge (m N : ℕ) (hc : 1 ≤ C) (hz : 1 ≤ Z) :
    1 ≤ multiplier m N C Z := by
  unfold multiplier
  linarith [mul_nonneg (zero_le_one.trans hc) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)),
    Nat.cast_nonneg (α:=ℝ) (m*N+m*N)]

lemma select_cover (s : S.Physical v) (c : Scope S j N T A)
    (hm : 1 ≤ m) (hN : 1 ≤ decayPower S * (N:ℝ))
    (h : ∀ (I : Band) (T D : ℝ), S.t₀ ≤ T → 1 ≤ D →
      T / span I ≤ D^(m*N) → ∃ k : ℕ, (k:ℝ)+1 ≤ C*D ∧ D^(m*N) * S.W T ≤ reach S I k)
    (hC : 1 ≤ C) (I : Band) :
    ∃ k : ℕ, A^N * S.W T ≤ reach S I k ∧
      ∀ u, u ≤ T → u ≤ span I → (k:ℝ)+1 ≤ C*demand S m T A u := by
  let t := min T (span I)
  have ht : t ≤ T := min_le_left _ _
  obtain ⟨hA,hr⟩ := demand_dominates s c hm hN ht
  have hi : max 1 t ≤ span I := max_le (span_one I) (min_le_right _ _)
  have hT := (c.nonneg s).1
  obtain ⟨k,hk,hk'⟩ := h I T _ c.ht (demand_ge s c _ ht)
    ((div_le_div_of_nonneg_left hT.le (by positivity) hi).trans hr)
  refine ⟨k,(mul_le_mul_of_nonneg_right hA (s.W_pos hT).le).trans hk',?_⟩
  intro u hu hu'
  exact hk.trans (mul_le_mul_of_nonneg_left (demand_mono s c m (le_min hu hu'))
    (zero_le_one.trans hC))

lemma budget_bounds (s : S.Physical v) (c : Scope S j N T A)
    (hm : 1 ≤ m) (hN : 1 ≤ decayPower S * (N:ℝ)) (hρ : 0 < ρ)
    (hZ : 1 ≤ Z) (hslow : slow m N ρ) (hI : span I ≤ A^N*T)
    (hn : (n:ℝ)+1 ≤ allowance ρ Z I j) (hh : h ≤ T) (hi : h ≤ span I)
    (hk : (k:ℝ)+1 ≤ C*demand S m T A h)
    (hx : 0 ≤ x) (hx' : x ≤ A^N * S.W T) :
    0 ≤ budget S I (precision n k) h x ∧
      budget S I (precision n k) h x ≤ multiplier m N C Z * demand S m T A h := by
  obtain ⟨hA,hr⟩ := demand_dominates s c hm hN hh
  have hp := s.errW_pos (span I)
  have hi' := span_pos I
  have hd := demand_ge s c m hh
  obtain ⟨h1,h2,h3⟩ := range_powers s c hI (max_le (span_one I) hi) hA hr
  have h4 := scale_log hd (div_nonneg hx hp.le)
    ((div_le_div_of_nonneg_right hx' hp.le).trans h3)
  have h5 := scale_log hd (by positivity) h2
  have h6 := hn.trans (slow_rate hρ hZ hslow hd h1)
  have h7 := mul_le_mul_of_nonneg_right hk (Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num))
  constructor
  · unfold budget
    have h8 := Real.log_nonneg (show 1 ≤ 2+span I / max 1 h by
      linarith [div_pos hi' (show 0 < max 1 h by positivity)])
    linarith [precision_ge n k, Real.log_nonneg
      (show 1 ≤ 2 + x / S.errW (span I) by linarith [div_nonneg hx hp.le])]
  · simp only [budget,multiplier,precision,Nat.cast_add,Nat.cast_one] at *
    linarith only [h4,h5,h6,h7]

end TetrominoDeposition.Shells.Variables
