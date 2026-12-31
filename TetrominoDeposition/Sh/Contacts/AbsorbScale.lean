/-
Le Chen. T:sh-order. Rescale the term from successful replacements in
E:sh-contacts-11. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.AbsorbPowers

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts.Absorb

/-- Enlarge a single constant before choosing the slab or the allowance.
The first bound pays for the gain cost and the second for the length. -/
def enlarged (K C L : ℝ) : ℝ := max K (max (K * C) (K * (2 * L)))

lemma enlarged_one {K : ℝ} (hK : 1 ≤ K) (C L : ℝ) : 1 ≤ enlarged K C L :=
  hK.trans (le_max_left _ _)

/-- Both occurrences of the slab length have uniform power bounds.
One can take a still larger common constant U. -/
lemma rescale {I : ℝ → ℝ} {ρ lam L C x b K U : ℝ} {w ℓ : ℕ}
    {G : ℝ → ℝ≥0∞} (hG : Monotone G)
    (hl : Cell.Slab.Lengths I ρ lam L C x b w ℓ) (hx : 1 ≤ x)
    (hK : 1 ≤ K) (hU : enlarged K C L ≤ U) :
    ENNReal.ofReal (K * (1 + x)^K * Real.exp (K * ℓ * I b)) * G (K * ℓ) ≤
      ENNReal.ofReal (U * (1 + x)^U * Real.exp (U * x ^ (1 - lam))) * G (U * x ^ (1 + ρ)) := by
  obtain ⟨hku, rest⟩ := max_le_iff.mp hU
  obtain ⟨hcu, hlu⟩ := max_le_iff.mp rest
  have hlen := slab_argument hl hx (zero_le_one.trans hK) hlu
  have hcost : K * ℓ * I b ≤ U * x ^ (1 - lam) := by
    have hrate : (ℓ : ℝ) * I b ≤ C * x ^ (1 - lam) := hl.2.2.2.2.2.2.2.2.2
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hrate (zero_le_one.trans hK)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcu (by positivity)
  have hpow : (1 + x)^K ≤ (1 + x)^U :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hku
  refine (mul_le_mul_right (hG hlen) _).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  have hu : 0 ≤ U := (zero_le_one.trans hK).trans hku
  exact mul_le_mul (mul_le_mul hku hpow (by positivity) hu)
    (Real.exp_le_exp.mpr hcost) (Real.exp_nonneg _) (by positivity)

end TetrominoDeposition.Sh.Contacts.Absorb
