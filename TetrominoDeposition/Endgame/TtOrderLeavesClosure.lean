/-
Le Chen. Assembly, proof: `ttOrder: TtOrder`. The seven inputs give T:tt-order at α.
Every other step is a confirmed theorem; this file only composes them.
-/
module

public import TetrominoDeposition.Endgame.TtOrderLeavesEarly
public import TetrominoDeposition.Ages.ScoreSupplyTestClosure
public import TetrominoDeposition.Ages.AgeInputSupplyProof
public import TetrominoDeposition.Cell.RecentClocksClosure
public import TetrominoDeposition.Gaussian.FlatMixedClosure
public import TetrominoDeposition.Gaussian.MixedTransferClosure
public import TetrominoDeposition.Gaussian.ProfileInputClosure
public import TetrominoDeposition.Gaussian.CommonWalkClosure
public import TetrominoDeposition.Cell.GivenLawClosure
public import TetrominoDeposition.Cell.BlockCompareClosure
public import TetrominoDeposition.Cell.SquareBlocksClosure
public import TetrominoDeposition.Endgame.GaussianWindowClosure
public import TetrominoDeposition.Endgame.TripleReaderClosure
public import TetrominoDeposition.Endgame.LocalSupplyClosure
public import TetrominoDeposition.Endgame.CurvatureSupplyClosure
public import TetrominoDeposition.Endgame.ComparedSupplyClosure
public import TetrominoDeposition.Endgame.RestrictedSupplyClosure
public import TetrominoDeposition.Endgame.TtOrderClosure

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace TetrominoDeposition.Endgame

open Cell Graphical Ages

universe u

/-- T01, assembly. T:tt-order at a positive fraction from seven inputs, proved in other files. -/
theorem ttOrder : TtOrder.{u} := by
  intro α hα h1 h2 h3 h4 h5 h6 h7
  obtain ⟨-, lc⟩ := slopes_cover α hα h5
  have fm := flat_moments α hα h1 h2 h3 lc
  obtain ⟨v, B, ν₀, σ, S, cv, sp, hS, ph, af, sr, pt, ft, tp, lr, dir⟩ :=
    common_scale α hα fm h4 h6
  subst hS
  -- the mixing of the flat side, from the exchange table at this scale
  obtain ⟨I, ρ, ζ, g₀, hρ, hζ, hg, pr, mass, ue⟩ := h7 S v cv ph
  obtain ⟨β, ε₀, hβ, hε₀, fx⟩ :=
    Gaussian.flatMixedSupply α hα S v ph fm I ρ ζ g₀ hρ hζ hg pr mass ue
  -- the recent clocks, from the ages
  obtain ⟨a, ha, γ, hγ, C₀, hC₀, si⟩ :=
    Ages.speedInputSupply α hα (Ages.cellAgesSupply α hα) h5
  have ai := Ages.ageInputSupply α hα a ha γ hγ C₀ hC₀ (Ages.testSupply α hα a ha) si
  have rc := recentClocksSupply α hα a ha γ hγ ai v S.B sp ft.1 lr
  -- the stationary law is mixed, and has a walk with the same step variance
  obtain ⟨pi, -⟩ := Gaussian.profileSupply.1 α (v 0) σ sr
  have af3 : Ages.AtFraction.{u} α fun X =>
      X.FlatLimit ν₀ ∧ X.Invariant ν₀ ∧ physicalLaw X ν₀ = σ :=
    fun Ω _ X hX => ⟨(af Ω X hX).1, (af Ω X hX).2.1, (af Ω X hX).2.2.1⟩
  obtain ⟨hσ, hδ, mx⟩ := Gaussian.mixedTransfer α hα S.B β ε₀ hβ hε₀ fx rc fm ν₀ σ af3 pi
  have := hσ
  obtain ⟨hδ₀, hδ₀', mx₀, Dw, ν, sv, hν, wk⟩ :=
    Gaussian.commonWalkSupply σ (min β (ε₀/3)) hδ pi mx
  have := hν
  -- the square blocks and the window of offers
  have gl := givenLaw α hα S v σ sp.2.2.2.2.1 sp.2.2.2.1 pt ft.1 sr
  have bc := blockCompare α hα S.B (v 0) σ sp.2.2.2.1 gl sr fm
  have pw := power_lower sp lr
  have sq := squareBlocks α hα v S.B σ sp pw ft sr fm bc
  obtain ⟨p, c, t₀, hp, hc, hpw⟩ := pw
  have hev : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ p ≤ (fun n : ℕ => S.B n) n :=
    (eventually_ge_atTop ⌈t₀⌉₊).mono fun n hn => hpw n (Nat.ceil_le.mp hn)
  obtain ⟨w, d₀, ε, e, K, hε, hεd, hdw, h5e, -, -, cmp⟩ :=
    gaussianWindow (fun n : ℕ => S.B n) p c hp hc hev σ _ Dw hδ₀ hδ₀' pi mx₀ sv sq
  -- one reference clock space and the three supplies there
  obtain ⟨Ω, ms, P, mp, N, M, hm⟩ := bits_exist.{u} α
  have := mp
  obtain ⟨⟨g, rp⟩, -⟩ := tripleReader.{u} (v 0)
  obtain ⟨hv, sc, -, -, -, lb⟩ := localSupply α hα v S.B cv sp ft Ω P N M hm
  have hD : 0 < Dw := sv.1
  have cb := curvatureSupply α hα ν Dw hD wk Ω P (lineData v S.B N M) S.B hm hv sc
    (fun _ => rfl) dir (lb Dw ν wk)
  have cp := comparedSupply α hα v S.B cv sp ft g rp Ω P N M hm σ sr Dw ν hD wk
    w d₀ ε e hε hεd hdw h5e (cmp ν wk)
  have rs := restrictedSupply α hα v S.B cv sp ft g rp Ω P N M hm Dw ν wk ε hε
  exact ttOrderFromSupplies α hα S v ph ft.1 tp
    ⟨Ω, ms, P, N, M, g, ν, Dw, ε, e, hD, hε, h5e, cb, cp, rs⟩

end TetrominoDeposition.Endgame
