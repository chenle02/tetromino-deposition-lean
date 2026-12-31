module

public import TetrominoDeposition.Ordered.Threshold
public import TetrominoDeposition.Ordered.InterfacesClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {n r a β γ K B : ℝ} {b : ℕ}

/-- For fixed radius parameters, select the tolerance using only
the dyadic interval. Neither lists nor offers enter any constant. -/
lemma conditional_uniform {W : ℕ → ℝ} {I : Table} {ζ g : ℝ}
    (hr : 0 < r) (hu : r < 1/2) (input : Inputs W I r ζ g) :
    UniformExchange W I r ζ g := by
  have hl := slope_pos hr
  obtain ⟨ε, hε, he, nextStep⟩ := conditionalInterfaces (slope r / 2) (2 * slope r)
    (half_pos hl) (mul_pos (by norm_num) hl)
  obtain ⟨C, q, hC, hq, b, a, hb, ha, family⟩ := input ε hε he
  obtain ⟨hd, hu', _⟩ := loss_margin ha
  obtain ⟨γ, hg, finite⟩ := nextStep b C q (lossPower a) hb hC hq hd hu'
  obtain ⟨K, B, hK, hfamily⟩ := family (γ/2) (half_pos hg)
  refine ⟨γ, hg, ?_⟩
  filter_upwards [hfamily, estimate_scale hr hu ha hg b hK B] with n hs scale
  intro x y hx hy
  obtain ⟨η, c, M, S, D, R, hest, O, X, F, A, Y, mO, mX, mF, mA,
    τ, Q, ν, ρ, hτ, hQ, hν, hρ, l, u, u₁, u₂, T, p, h₁, h₂, ht, ht', ho,
    ho', hd, hd', hv, hlocal, hsh, hw, hopt, hm, hmatch⟩ := hs x y hx hy
  obtain ⟨hη,hc,hM,hS,hD⟩ := hest.pos
  have result := finite n _ η c M S D R hη hc hM hS hD (scale η c M S D R hest)
    O X F A Y τ Q ν ρ l u u₁ u₂ T p ht ht' ho ho' hd hd' hv hlocal hsh hw hopt hm hmatch
  dsimp only
  rw [h₁, h₂]
  exact result

end TetrominoDeposition.Ordered
