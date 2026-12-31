/-
Le Chen. Assemble both comparisons for the same normalized laws. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleAssemblyIdentification
public import TetrominoDeposition.Endgame.TripleMomentsClosure
public import TetrominoDeposition.Endgame.TripleOffersClosure
public import TetrominoDeposition.Endgame.DoubleMomentsClosure

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace TetrominoDeposition.Endgame

/-- Conditional on the split, spatial comparison, first-interval couplings
and unnormalized moment estimates. The output feeds DoubleCurvature. -/
theorem tripleAssembly : TripleAssembly := by
  intro b d d₀ ε e D hs hε hεd hd he hD σ ν _ _ μ _ α _ ρ _ M _ F _
    r ω ω' P Q hw hσ hc ha hb hsplit hg ht hl
  have hP (n : ℕ) : IsProbabilityMeasure (P n) := by
    unfold P Triple.middleLaw
    infer_instance
  have hQ (n : ℕ) : IsProbabilityMeasure (Q n) := by
    unfold Q Triple.freshLaw
    infer_instance
  refine ⟨hP, hQ, ?_⟩
  obtain ⟨hμ, hsecond⟩ : (∀ᶠ n : ℕ in atTop, Offers.Pinned (μ n)) ∧
      Offers.Second b r ρ μ ν P Q := by
    rw [Offers.Second, ← eventually_and]
    filter_upwards [hsplit] with n hn
    have h := tripleIdentification (M n) (F n) (ρ n) (μ n) ν hw.1 hn.1
    exact ⟨h.1, hn.2, h.2 (b n) (r n)⟩
  have hm := tripleMoments b ε hε hs ω ω' P Q hg ht hl
    (Eventually.of_forall fun _ => ⟨rfl, rfl⟩)
  have hmid := middleOffers b d d₀ e D hs (hε.trans hεd) hd
    ((mul_pos (by norm_num) hε).trans he) hD σ ν μ α hw hσ hμ hc ha hb
  have hoff := tripleOffers b d₀ ε e hs hε hεd he μ ν ρ P Q hμ hw.1 hmid hsecond hm.1 hm.2
  exact doubleMoments P Q ε e hε he hm.1 hm.2 hoff

end TetrominoDeposition.Endgame
