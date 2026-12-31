/-
Le Chen. Proof. The bounds of X05 and the realization of X11 give Ordered.Inputs, hence
the uniform exchange. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.UniformTarget
public import TetrominoDeposition.Exchange.TimesClosure
public import TetrominoDeposition.Ordered.Uniform

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Exchange

/-- Put the actual shell frequency in place of zero, with a larger constant. -/
lemma estimates_shell {n a β K K' B η c M S D R : ℝ} (hn : 1 ≤ n) (hK : 0 < K) (hK' : 0 < K')
    (h : Ordered.Estimates n a β K B 0 c M S D R) (h0 : 0 ≤ η)
    (hη : η ≤ K' * n ^ (-20 : ℝ)) : Ordered.Estimates n a β (K+K') B η c M S D R := by
  have hn0 : 0 ≤ n := zero_le_one.trans hn
  have up : ∀ {x y : ℝ}, 0 ≤ y → x ≤ K * y → x ≤ (K+K') * y := fun hy hx => by
    nlinarith [mul_nonneg hK'.le hy]
  refine ⟨⟨h0, h.pos.2⟩, ?_, up (Real.rpow_nonneg hn0 _) h.volume,
    up (Real.rpow_nonneg (Real.log_nonneg hn) _) h.envelope, up (Real.rpow_nonneg hn0 _) h.total,
    up (Real.rpow_nonneg hn0 _) h.discarded, up (Real.rpow_nonneg hn0 _) h.restored⟩
  nlinarith [mul_nonneg hK.le (Real.rpow_nonneg hn0 (-20 : ℝ))]

theorem uniformExchangeSupply.{u,s,t,y} : UniformExchangeSupply.{u,s,t,y} := by
  intro b b₀ hb hb₀ Ω _ P _ F η h0 h1 hζ hζ' hη hg hg' hR hM hT hZ hY hC hW hS ρ hρ hρ1 hgρ hX I hI
  have copy := (times b b₀ hb hb₀ Ω P F η h0 h1 hζ hζ' hη hg hg' hR hM hT hZ hY hC hW hS).2
    ρ hρ (by linarith) hgρ
  refine Ordered.conditional_uniform.{0,u,s,t,y} hρ hρ1 fun ε hε hε' => ?_
  obtain ⟨C, q, K', j, bad, hC, hq, hK', hj, hbad, hX⟩ := hX ε hε hε'
  obtain ⟨a, ha, hO⟩ := (copy bad hbad).1
  refine ⟨C, q, hC, hq, j, a, hj, ha, fun β hβ => ?_⟩
  obtain ⟨K, B, hK, hO⟩ := hO β hβ
  refine ⟨K+K', B, by positivity, ?_⟩
  filter_upwards [hO, hX, hI, eventually_ge_atTop 1] with n hO hX hI hn l h hl hh
  obtain ⟨hprob, M, S, D, R, hE, hO⟩ := hO
  obtain ⟨ξ, hξ, hξ', G, A, Y, mG, mA, ν, κ, hν, hκ, T, p, r⟩ := hX l h hl hh
  obtain ⟨u, ht, ho, hd⟩ := hO l hl
  obtain ⟨u', ht', ho', hd'⟩ := hO h hh
  exact ⟨ξ, F.volume ρ n, M, S, D, R,
    estimates_shell (by exact_mod_cast hn) hK hK' hE hξ hξ',
    Cut, Ω, G, A, Y, inferInstance, inferInstance, mG, mA, F.bulkLaw ρ n, P, ν, κ,
    hprob, inferInstance, hν, hκ, F.experiment P b₀ bad n l, F.experiment P b₀ bad n h, u, u', T, p,
    hI l hl, hI h hh, ht, ht', ho, ho', hd, hd', r.support, r.locality, r.shells, r.windows,
    r.options, r.meetings, r.matching⟩

end TetrominoDeposition.Exchange
