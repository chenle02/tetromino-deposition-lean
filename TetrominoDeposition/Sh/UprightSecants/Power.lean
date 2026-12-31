/-
Le Chen. T:sh-order, I4b, following SQ1 Q5. The power lower bound for the speed increment
from the decay of the admissible slope, second half of E:sh-scales-4. Book, Chapter 20. Proof
only; the target is Sh/UprightScalesTarget.lean. Adapted from Sh/Secants/Power.lean for the
upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScalesTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set

namespace TetrominoDeposition.Sh.UprightSecants

open Graphical

/-- A smaller exponent and a larger constant keep the decay bound at ages at least one. -/
lemma decay_weaken {h : Time → ℝ} {σ C σ' C' : ℝ} (hσ' : σ' ≤ σ) (hC : C ≤ C')
    (hC0 : 0 ≤ C) (hd : ∀ t : Time, 1 ≤ t → h t ≤ C * (t : ℝ) ^ (-σ)) :
    ∀ t : Time, 1 ≤ t → h t ≤ C' * (t : ℝ) ^ (-σ') := by
  intro t ht
  have h1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hp : (t : ℝ) ^ (-σ) ≤ (t : ℝ) ^ (-σ') :=
    Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  have hn : 0 ≤ (t : ℝ) ^ (-σ) := Real.rpow_nonneg (by positivity) _
  calc h t ≤ C * (t : ℝ) ^ (-σ) := hd t ht
    _ ≤ C' * (t : ℝ) ^ (-σ') := mul_le_mul hC hp hn (hC0.trans hC)

/-- D at one positive slope a: at the age where the decay bound is a/2 the slope a is not
admissible, so the increment at a exceeds B/T ≥ 1/T. -/
lemma power_pos {g : ℝ → ℝ} {L B h : Time → ℝ} {h₀ σ C a : ℝ}
    (hE : Upright.Scale.Envelope g L B h h₀) (hσ : 0 < σ) (hC : 1 ≤ C)
    (hd : ∀ t : Time, 1 ≤ t → h t ≤ C * (t : ℝ) ^ (-σ))
    (ha : 0 < a) (ha₀ : a ≤ h₀) (h₀1 : h₀ ≤ 1) :
    (a / (2 * C)) ^ σ⁻¹ < g a - g 0 := by
  set x : ℝ := 2 * C / a with hx
  have hx1 : 1 ≤ x := by rw [hx, le_div_iff₀ ha]; linarith
  have hx0 : 0 < x := by linarith
  let T : Time := ⟨x ^ σ⁻¹, Real.rpow_nonneg hx0.le _⟩
  have hTr : (T : ℝ) = x ^ σ⁻¹ := rfl
  have hT1 : 1 ≤ T := by
    rw [← NNReal.coe_le_coe, hTr, NNReal.coe_one]
    exact Real.one_le_rpow hx1 (inv_nonneg.mpr hσ.le)
  have hTp : 0 < (T : ℝ) := by rw [hTr]; positivity
  obtain ⟨hB, -, -, hG⟩ := hE T hT1
  have hTσ : (T : ℝ) ^ (-σ) = a / (2 * C) := by
    rw [hTr, ← Real.rpow_mul hx0.le, show σ⁻¹ * -σ = -1 by field_simp, Real.rpow_neg_one,
      hx, inv_div]
  have hh : h T < a := by
    calc h T ≤ C * (T : ℝ) ^ (-σ) := hd T hT1
      _ = a / 2 := by rw [hTσ]; field_simp
      _ < a := by linarith
  have hna : B T < (T : ℝ) * (g a - g 0) := by
    by_contra hle
    exact (not_le.mpr hh) (hG.2 ⟨⟨ha.le, ha₀⟩, not_lt.mp hle⟩)
  have h1T : 1 / (T : ℝ) < g a - g 0 := by
    rw [div_lt_iff₀ hTp]; linarith
  have he : 1 / (T : ℝ) = (a / (2 * C)) ^ σ⁻¹ := by
    rw [hTr, one_div, ← Real.inv_rpow hx0.le, hx, inv_div]
  rwa [he] at h1T

/-- Second half of E:sh-scales-4. The decay of one envelope with cap h₀ ≤ 1 gives
c|b|^q ≤ g b - g 0 on the closed band, with q > 1, using that the speed is even. -/
theorem power_of_decay {g : ℝ → ℝ} {L B h : Time → ℝ} {h₀ σ C : ℝ}
    (hE : Upright.Scale.Envelope g L B h h₀) (h₀1 : h₀ ≤ 1) (hσ : 0 < σ) (hC : 0 < C)
    (hd : ∀ t : Time, 1 ≤ t → h t ≤ C * (t : ℝ) ^ (-σ)) (hev : ∀ u : ℝ, g (-u) = g u) :
    ∃ q c : ℝ, 1 < q ∧ 0 < c ∧ ∀ b : ℝ, |b| ≤ h₀ → c * |b| ^ q ≤ g b - g 0 := by
  set σ' : ℝ := min σ (1 / 2) with hσ'd
  set C' : ℝ := max C 1 with hC'd
  have hσ' : 0 < σ' := lt_min hσ (by norm_num)
  have hσ'2 : σ' ≤ 1 / 2 := min_le_right _ _
  have hC'1 : 1 ≤ C' := le_max_right _ _
  have hd' := decay_weaken (min_le_left σ (1 / 2)) (le_max_left C 1) hC.le hd
  have hq : 1 < σ'⁻¹ := by
    rw [lt_inv_comm₀ one_pos hσ', inv_one]; linarith
  refine ⟨σ'⁻¹, (2 * C')⁻¹ ^ σ'⁻¹, hq, by positivity, fun b hb => ?_⟩
  rcases eq_or_lt_of_le (abs_nonneg b) with h0 | hpos
  · have hb0 : b = 0 := abs_eq_zero.mp h0.symm
    rw [← h0, Real.zero_rpow (by positivity), mul_zero, hb0, sub_self]
  · have hgb : g b = g |b| := by
      rcases abs_choice b with h | h <;> rw [h]
      rw [hev]
    have hlt := power_pos hE hσ' hC'1 hd' hpos hb h₀1
    have he : (2 * C')⁻¹ ^ σ'⁻¹ * |b| ^ σ'⁻¹ = (|b| / (2 * C')) ^ σ'⁻¹ := by
      rw [div_eq_mul_inv, Real.mul_rpow hpos.le (by positivity), mul_comm]
    rw [he, hgb]
    exact hlt.le

end TetrominoDeposition.Sh.UprightSecants
