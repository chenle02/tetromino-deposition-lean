/-
Le Chen. The fresh interval and the two far ends with one covariance at each age. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleFarComparison

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Endgame

open Triple Triple.Far

/-- Fresh and Far on the same two samples used for the normalized triples.
The same radius r(n) is used for the gains at both ages. -/
theorem tripleFar : TripleFar := by
  intro b ε D he hs hn ν _ M _ F _ κ _ Λ _ r ω ω' U V K hw hm ha hg ht hc hsep
  constructor
  · exact ha.mono fun n h => fresh_eq h.2.2 (r n)
  have hraw : ∀ᶠ n : ℕ in atTop, (Λ n).map Prod.fst = ω n :=
    hc.1.mono fun _ h => raw_law h
  have hi : ∀ᶠ n : ℕ in atTop, MemLp (fun s => s.2.1 ^ 2) 2 (Λ n) := by
    filter_upwards [hm, hc.1] with n h h'
    exact inner_square hw h h'
  obtain ⟨hb, hr, _⟩ := scale_bounds he hs
  obtain ⟨h₀, hp, hm, h₂, _⟩ := hg
  have zero := pull measurable_fst hraw (h₀.growth hb)
  have two := pull measurable_fst hraw (h₂.growth hb)
  have hg : Growth Λ (size b ε) gain := two.sub zero
  have hj := pull measurable_fst hraw ((hp.growth hb).sub (hm.growth hb))
  have hd := pull measurable_fst hraw ((ht.1.growth hr).sub (ht.2.1.growth hr))
  have hfar := comparison he hs hn hg hj hd hc hsep hi
  intro m hm
  obtain ⟨C, hC, h⟩ := hfar m hm
  refine ⟨C, hC, ?_⟩
  filter_upwards [ha, hraw, h, second two, second zero, fourth hd] with n ha hr h h₂ h₀ hd
  change |middleCov (r n) (M n) - (ageCov κ (2 * n) (r n) - ageCov κ n (r n))| ≤ _
  have hr' : (Λ n).map Prod.fst = (M n).map (readMiddle (r n)) := hr
  rw [middle_eq hr', age_eq hr' .gainTwo ha.2.1, age_eq hr' .gainZero ha.1]
  have heq : covariance gain (fun s => delta s ^ 2) (Λ n) =
      covariance (fun s => s.1 .gainTwo) (fun s => delta s ^ 2) (Λ n) -
        covariance (fun s => s.1 .gainZero) (fun s => delta s ^ 2) (Λ n) :=
    covariance_sub_left h₂ h₀ hd
  rw [← heq]
  exact h

end TetrominoDeposition.Endgame
