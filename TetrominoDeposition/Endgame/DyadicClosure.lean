/-
Le Chen. The deterministic finish of the variance comparison. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.DyadicWindow

@[expose] public section
noncomputable section

open Filter

namespace TetrominoDeposition.Endgame

open TetrominoDeposition.Endgame.Dyadic

/-- Conditional on the scale, curvature, doubling and variance estimates in the statement. This
step has no clock input. -/
theorem dyadicOrder : DyadicOrder := by
  intro R B V hp hR hE hW hV
  obtain ⟨c, C, hc, hC, hR⟩ := hR
  obtain ⟨δ, A, hd, hA, hE⟩ := hE
  obtain ⟨a, b, ha, hb, hW⟩ := hW
  obtain ⟨d, D, hd', hD, hV⟩ := hV
  obtain ⟨l, hl, hlim⟩ := curvature_limit R B hc hd hA hp (hR.mono fun _ h => h.1) hE
  have hcube := real_cube B (by positivity) (by positivity) ha hb hp
    (dyadic_cube R B hc hC hl hR hlim) hW
  have hs := real_square B (by positivity) (by positivity) hp hcube
  let low := d * (a^3 * (l/2/C) / 2) ^ (2/3 : ℝ)
  let high := D * (b^3 * (2*l/c)) ^ (2/3 : ℝ)
  obtain ⟨t₀, ht⟩ := eventually_atTop.mp (hs.and hV)
  refine ⟨low, max low high, max 1 t₀, by unfold low; positivity,
    le_max_left _ _, by positivity, ?_⟩
  intro t ht'
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ht t (le_of_max_le_right ht')
  constructor
  · unfold low
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h1 hd'.le).trans h3
  · have ht0 : 0 ≤ t := le_trans zero_le_one (le_of_max_le_left ht')
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right low high)
      (Real.rpow_nonneg ht0 (2/3 : ℝ)))
    unfold high
    rw [mul_assoc]
    exact h4.trans (mul_le_mul_of_nonneg_left h2 hD.le)

end TetrominoDeposition.Endgame
