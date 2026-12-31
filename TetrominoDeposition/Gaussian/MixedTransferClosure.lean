/-
Le Chen. Passage from finite tests to the stationary profile. G03, Chapter 16.
-/
module

public import TetrominoDeposition.Gaussian.MixedTransferClosure.Rates
public import TetrominoDeposition.Gaussian.MixedTransferClosure.Sizes
public import TetrominoDeposition.Cell.Bits

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Gaussian

open Graphical Cell

open Transfer

universe u

/-- On the common physical law, the finite-horizon normalized estimate
and the common-clock estimate imply the full stationary mixed moment. -/
theorem mixedTransfer : MixedTransfer.{u} := by
  intro α hα B β ε hβ hε finite recent moments ν σ law profile
  obtain ⟨Ω, _, P, hP, U, V, hUV⟩ := bits_exist.{u} α
  let X : Ages.Diagram Ω := ⟨α, hα, P, hP, U, V, hUV⟩
  obtain ⟨lim, inv, image⟩ := law Ω X rfl
  obtain ⟨hp, A, r₀, hA, h₀, coupled⟩ :=
    recent_coupling (X := X) recent lim inv image
  let _ : IsProbabilityMeasure σ := hp
  let δ := min β (ε/3)
  have hd : 0 < δ := lt_min hβ (by positivity)
  refine ⟨hp, hd, ?_⟩
  obtain ⟨K, hK, hs⟩ := fourth_profile profile
  obtain ⟨L, hL, hf⟩ := flat_fourth moments
  obtain ⟨N, hN, c, C, hc, hC, hlarge⟩ := finite
  apply all_sizes (C := 2*A/c + 4*(K+L) + C) profile hK (by positivity) hd hs
  filter_upwards [hlarge, hN.eventually (eventually_ge_atTop r₀),
    eventually_ge_atTop (1 : ℕ)] with m hm ht hm'
  intro a
  have hflat := hf Ω X rfl (N m) (h₀.trans ht) m hm'
  exact large_cost hm' hA hK hL hc hC hd (min_le_left _ _) (min_le_right _ _)
    hm.1 (coupled (N m) ht) (hs m hm') hflat a
    (hm.2 Ω X rfl a.k a.low a.high a.I a.ne a.sub a.f a.zero)

end TetrominoDeposition.Gaussian
