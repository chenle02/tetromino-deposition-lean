/-
Le Chen. One physical bound for all walks with the given variance. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleGaussianRate

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Endgame

open Gaussian

open Triple.Conversion
open scoped NNReal

/-- The comparison uses the time window throughout. Only the spatial
estimate is applied at the larger rounded radius. -/
theorem tripleGaussian : TripleGaussian := by
  intro b p c hp hc hb σ _ D h
  obtain ⟨a, C, n₀, ha, hC, h₀, hspace⟩ := h
  let d := p * a
  let e := 2 * p * a - d / 2
  let K := 2 * C * (c ^ 2) ^ (-a)
  have hd : 0 < d := mul_pos hp ha
  have hK : 0 < K := by unfold K; positivity
  have hall : ∀ᶠ n : ℕ in atTop, ∀ (ν : Law) [IsProbabilityMeasure ν], Walk ν D →
      ∀ (I : Finset ℤ) (hI : I.Nonempty), I ⊆ radius (Offers.window b d n) →
      ∀ f : ℤ → ℝ, Integrable (offered I hI f) σ ∧ Integrable (offered I hI f) ν ∧
        |(∫ X, offered I hI f X ∂σ) - (∫ X, offered I hI f X ∂ν)| ≤
          K * b n * (n : ℝ) ^ (-e) := by
    filter_upwards [hb, reaches hp hc hd hb h₀] with n hn hh
    intro ν _ hw I hI hi f
    obtain ⟨hσ, hν, hgap⟩ := hspace ν hw (Doubling.radius b d n) hh.2.2
      I hI (hi.trans (sites b d n)) f
    exact ⟨hσ, hν, hgap.trans (rate hh.1 hc hd ha hC hh.2.1 hn)⟩
  refine ⟨d, d / 2, d / 10, e, K, by positivity, by linarith, by linarith,
    ?_, hK, hall, ?_⟩
  · unfold e d
    linarith only [show 0 < p * a from hd]
  · intro ν _ hw
    exact ⟨K, hK, hall.mono fun _ h => h ν hw⟩

end TetrominoDeposition.Endgame
