/-
Le Chen. T:sh-order. Uniform scalar absorption from E:sh-contacts-11. Book, Chapter
20.
-/
module

public import TetrominoDeposition.Sh.Contacts.AbsorbCost
public import TetrominoDeposition.Sh.Contacts.AbsorbPowers
public import TetrominoDeposition.Cell.PairedContactsAbsorb
public import TetrominoDeposition.Cell.PricedAbsorb

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts.Absorb

/-- Only the starting cutoff may depend on the duration. For large x use
(2x+1)t ≤ x³, then save one extra power of x to pay for the prefactor. -/
lemma start_bound {p L t : ℝ} (hp : 0 < p) (hL : 1 ≤ L) (ht : 0 ≤ t) (j : ℕ) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ x : ℝ, U ≤ x →
      ENNReal.ofReal ((2 * x + 1) * t) ^ j ≤ ENNReal.ofReal (L * Real.exp (L * x ^ p)) := by
  obtain ⟨R, _, he⟩ := Cell.FixedCount.power_exp (zero_lt_one.trans_le hL) hp (3*j+1)
  refine ⟨max 3 (max t R), (by norm_num : (1:ℝ) ≤ 3).trans (le_max_left _ _), fun x hx => ?_⟩
  obtain ⟨h₃, h'⟩ := max_le_iff.mp hx
  obtain ⟨ht', hR⟩ := max_le_iff.mp h'
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hbase : (2 * x + 1) * t ≤ x ^ (3 : ℕ) := by
    calc
      _ ≤ x ^ (2 : ℕ) * x := mul_le_mul (by nlinarith) ht' ht (by positivity)
      _ = _ := by ring
  rw [← ENNReal.ofReal_pow (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (pow_le_pow_left₀ (by positivity) hbase j).trans ?_
  rw [← pow_mul]
  refine le_trans ?_ (le_mul_of_one_le_left (Real.exp_nonneg _) hL)
  apply le_of_mul_le_mul_right _ hx0
  rw [← pow_succ]
  exact (he x hx1).trans ((mul_le_mul_of_nonneg_right hR (Real.exp_nonneg _)).trans_eq
    (mul_comm _ _))

/-- The constant is uniform over the duration and all choices giving the
same scalar recurrence. Take F and G to be successive contact moments.
The tail includes the dyadic cutoff x ≤ D 2^l. -/
lemma uniform {K K₀ A D c H ρ lam η₀ η ω : ℝ}
    (hK : 1 ≤ K) (hK₀ : 1 ≤ K₀) (hA : 0 < A) (hD : 0 < D)
    (hc : 0 < c) (hH : 1 ≤ H) (hρ : 0 < ρ) (hη₀ : η₀ < 1)
    (hη : η < 1) (hω : ω < η)
    (hgap : max (1 - lam) ((1 + ρ) * (1 - η₀)) < 1 - η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (F G : ℝ → ℝ≥0∞) (t : ℝ) (j : ℕ), 0 ≤ t → Monotone F →
      (∀ x, 1 ≤ x → F x ≤ ENNReal.ofReal ((2 * x + 1) * t) ^ j) →
      (∀ y, 1 ≤ y → G y ≤ ENNReal.ofReal (K₀ * Real.exp (K₀ * y ^ (1 - η₀)))) →
      (∀ x, H ≤ x →
        F x ≤ ENNReal.ofReal (K * (1 + x)^K * Real.exp (K * x ^ (1 - lam))) *
          G (K * x ^ (1 + ρ)) + Cell.FixedCount.tail F A D c (1 - ω) x) →
      ∀ x, 1 ≤ x → F x ≤ ENNReal.ofReal (C * Real.exp (C * x ^ (1 - η))) := by
  obtain ⟨hδ, hq⟩ := max_lt_iff.mp hgap
  have hp := sub_pos.mpr hη
  obtain ⟨L, hL, cost⟩ := previous_cost hK hK₀ hρ hη₀ hp hδ.le hq.le
  obtain ⟨C, hC, absorb⟩ := Cell.PairedBound.absorb hA hD hc hp
    (show 1 - η < 1 - ω by linarith) hL hH
  refine ⟨C, hC, fun F G t j ht hm hF hG hr => ?_⟩
  obtain ⟨U, hU, hu⟩ := start_bound hp hL ht j
  have h := absorb F 1 U zero_le_one hU hm
  simp only [mul_one] at h
  refine h (fun x hx => (hF x (hU.trans hx)).trans (hu x hx)) ?_
  intro x hx
  exact (hr x hx).trans (add_le_add (cost G hG x (hH.trans hx)) le_rfl)

end TetrominoDeposition.Sh.Contacts.Absorb
