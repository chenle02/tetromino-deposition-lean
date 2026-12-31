/-
Le Chen. After a common choice of representative the error fits on every piece. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Variables.LocalTestsCost

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

variable {S : Scales} {v : ℝ → ℝ} {T A h ρ Z x C K E L R : ℝ} {j n k m N : ℕ} {I : Band}

/-- The time and price inequalities have different units. -/
def Paid (S : Scales) (m : ℕ) (C U T E M : ℝ) (I : Band) :=
  ∀ h x, h ≤ T → h ≤ span I → 0 ≤ x → x ≤ M →
    C * budget S I U h x ^ m ≤ E * toll T (decayPower S) h ^ 2 ∧
    C * S.errB h * budget S I U h x ^ m ≤ E * toll T (decayPower S) h ^ 2

lemma pay_scale (s : S.Physical v) (c : Scope S j N T A)
    (hm : 1 ≤ m) (hh : h ≤ T)
    (hk : relative T h ^ S.a * max 1 (S.errB h) ≤ K * S.B T)
    (hx : 0 ≤ x) (hx' : x ≤ R * demand S m T A h)
    (hC : 1 ≤ C) (hw' : L ≤ max 1 (S.errB h)) :
    C * L * x ^ m ≤ (C * R^m * K) * S.B T * A * toll T (decayPower S) h ^ 2 := by
  have hc := zero_lt_one.trans_le hC
  have hh' := demand_ge s c m hh
  have hr := nonneg_of_mul_nonneg_left (hx.trans hx') (zero_lt_one.trans_le hh')
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hw' hc.le) (pow_le_pow_left₀ hx hx' m)
    (by positivity) (mul_nonneg hc.le (le_max_of_le_left zero_le_one))
  rw [mul_pow,demand_pow s c hm hh] at h1
  have h2 := payment (c.nonneg s).1 (c.nonneg s).2.le hk
  linarith only [h1,mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ C*R^m)]

lemma paid_cover (s : S.Physical v) {m N : ℕ} (hm : 1 ≤ m)
    (hN : 1 ≤ decayPower S * (N:ℝ)) (hρ : 0 < ρ)
    (hZ : 1 ≤ Z) (hslow : slow m N ρ) (hC : 1 ≤ C) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ j T A, Scope S j N T A →
      ∀ I, span I ≤ A^N*T → ∃ k, A^N * S.W T ≤ reach S I k ∧
        ∀ n : ℕ, (n:ℝ)+1 ≤ allowance ρ Z I j →
          Paid S m C (precision n k) T (L*S.B T*A) (A^N*S.W T) I := by
  obtain ⟨K,hK,h⟩ := s.frozen_bound
  obtain ⟨R,hR,h'⟩ := reach_cover s (m*N)
  refine ⟨C * multiplier m N R Z ^ m * K,one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (multiplier_ge _ _ hR hZ))) hK,?_⟩
  intro j T A c I hI
  obtain ⟨k,hk,h1⟩ := select_cover s c hm hN h' hR I
  refine ⟨k,hk,?_⟩
  intro n hn h₁ x hh hi hx hx'
  obtain ⟨h2,h3⟩ := budget_bounds s c hm hN hρ hZ hslow hI hn hh hi (h1 _ hh hi) hx hx'
  constructor
  · simpa only [mul_one] using pay_scale s c hm hh (h _ _ c.ht hh) h2 h3 hC (le_max_left 1 _)
  · exact pay_scale s c hm hh (h _ _ c.ht hh) h2 h3 hC (le_max_right _ _)

end TetrominoDeposition.Shells.Variables
