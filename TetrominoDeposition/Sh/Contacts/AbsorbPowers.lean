/-
Le Chen. T:sh-order. The exponent gap for the next moment. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Cell.SlabTarget
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Contacts.Absorb

/-- D. Choose ρ = 4β before the slab lengths. Once those lengths return a saving lam, choose the
new saving and the redraw loss. -/
lemma choose_powers {η₀ cap : ℝ} (hη₀ : 0 < η₀) (hcap : 0 < cap) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < cap ∧
      ∀ lam : ℝ, 0 < lam → ∃ η ω : ℝ, 0 < η ∧ η < 1 ∧
        0 < ω ∧ ω < η ∧ ω < lam / 4 ∧
        max (1 - lam) ((1 + ρ) * (1 - η₀)) < 1 - η := by
  obtain ⟨ρ, hρ, h⟩ := exists_between (lt_min hcap hη₀)
  obtain ⟨hc, hρ'⟩ := lt_min_iff.mp h
  refine ⟨ρ, hρ, hc, fun lam hl => ?_⟩
  let q := max (1 - lam) ((1 + ρ) * (1 - η₀))
  have hq : q < 1 := max_lt (sub_lt_self _ hl) (by nlinarith [mul_pos hρ hη₀])
  obtain ⟨η, he, hη⟩ := exists_between (lt_min zero_lt_one (sub_pos.mpr hq))
  obtain ⟨he', hq'⟩ := lt_min_iff.mp hη
  obtain ⟨ω, hw, hω⟩ := exists_between (lt_min he (show 0 < lam / 4 by positivity))
  obtain ⟨hw', hw''⟩ := lt_min_iff.mp hω
  exact ⟨η, ω, he, he', hw, hw', hw'', show q < 1 - η by linarith⟩

/-- The lower gain b ≥ x^(-ρ) converts the slab length to the
allowance used by the preceding moment. -/
lemma slab_argument {I : ℝ → ℝ} {ρ lam L C x b B K : ℝ} {w ℓ : ℕ}
    (hl : Cell.Slab.Lengths I ρ lam L C x b w ℓ) (hx : 1 ≤ x)
    (hB : 0 ≤ B) (hK : B * (2 * L) ≤ K) :
    B * ℓ ≤ K * x ^ (1 + ρ) := by
  obtain ⟨_, _, hb, _, _, _, _, hu, _⟩ := hl
  have h0 : 0 < x := zero_lt_one.trans_le hx
  have hmul : 1 ≤ x ^ ρ * b := by
    calc
      1 = x ^ ρ * x ^ (-ρ) := by
        rw [← Real.rpow_add h0, add_neg_cancel, Real.rpow_zero]
      _ ≤ x ^ ρ * b := mul_le_mul_of_nonneg_left hb (by positivity)
  calc
    B * ℓ ≤ B * ((x ^ ρ * b) * ℓ) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hmul) hB
    _ = B * x ^ ρ * (b * ℓ) := by ring
    _ ≤ B * x ^ ρ * (2 * L * x) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = B * (2 * L) * x ^ (1 + ρ) := by
      rw [Real.rpow_add h0, Real.rpow_one]
      ring
    _ ≤ K * x ^ (1 + ρ) := mul_le_mul_of_nonneg_right hK (by positivity)

end TetrominoDeposition.Sh.Contacts.Absorb
