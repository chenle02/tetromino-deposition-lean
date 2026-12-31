/-
Le Chen. For the constants of T:goe-flat: the assembly of T:tt-order at one positive fraction,
kept with its velocity, scale, profile, step variance and response. The steps are those of
`Endgame.ttOrder`; here the constants stay in the conclusion. Book, Chapter 18 and the proof
of T:tt-order.
-/
module

public import TetrominoDeposition.Goe.ConstantsSpeed
public import TetrominoDeposition.Goe.ConstantsLaw
public import TetrominoDeposition.Goe.ConstantsProfile
public import TetrominoDeposition.Endgame.TtOrderLeavesClosure

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Goe

open Cell Graphical Ages Endgame

universe u

/-- The constants at one fraction, from the seven inputs of `Endgame.ttOrder`. -/
theorem lineConstants_of (α : unitInterval) (hα : 0 < (α : ℝ))
    (h1 : PricedContacts.{u} α) (h2 : FixedSiteRecovery.{u} α) (h3 : LateReplacement.{u} α)
    (h4 : IncrementPrices.{u} α) (h5 : Ages.SavingBand.{u} α) (h6 : ZeroSlopeSaving.{u} α)
    (h7 : ∀ (S : Shells.Variables.Scales) (v : ℝ → ℝ), CommonVelocityOn.{u} α v → S.Physical v →
      ExchangeTable.{u} α (fun n : ℕ => S.W n)) : LineConstants.{u} α := by
  obtain ⟨-, lc⟩ := slopes_cover α hα h5
  have fm := flat_moments α hα h1 h2 h3 lc
  obtain ⟨v, B, ν₀, σ, S, cv, sp, hS, ph, af, sr, pt, ft, tp, lr, dir⟩ :=
    common_scale α hα fm h4 h6
  subst hS
  -- the mixing of the flat side
  obtain ⟨I, ρ, ζ, g₀, hρ, hζ, hg, pr, mass, ue⟩ := h7 S v cv ph
  obtain ⟨β, ε₀, hβ, hε₀, fx⟩ :=
    Gaussian.flatMixedSupply α hα S v ph fm I ρ ζ g₀ hρ hζ hg pr mass ue
  -- the recent clocks
  obtain ⟨a, ha, γ, hγ, C₀, hC₀, si⟩ :=
    Ages.speedInputSupply α hα (Ages.cellAgesSupply α hα) h5
  have ai := Ages.ageInputSupply α hα a ha γ hγ C₀ hC₀ (Ages.testSupply α hα a ha) si
  have rc := recentClocksSupply α hα a ha γ hγ ai v S.B sp ft.1 lr
  -- the stationary law, its step variance D and the walk with the same D
  obtain ⟨pi, -⟩ := Gaussian.profileSupply.1 α (v 0) σ sr
  have af3 : Ages.AtFraction.{u} α fun X =>
      X.FlatLimit ν₀ ∧ X.Invariant ν₀ ∧ physicalLaw X ν₀ = σ :=
    fun Ω _ X hX => ⟨(af Ω X hX).1, (af Ω X hX).2.1, (af Ω X hX).2.2.1⟩
  obtain ⟨hσ, hδ, mx⟩ := Gaussian.mixedTransfer α hα S.B β ε₀ hβ hε₀ fx rc fm ν₀ σ af3 pi
  have := hσ
  obtain ⟨hδ₀, hδ₀', mx₀, D, ν, sv, hν, wk⟩ :=
    Gaussian.commonWalkSupply σ (min β (ε₀/3)) hδ pi mx
  have := hν
  -- the window of offers
  have gl := givenLaw α hα S v σ sp.2.2.2.2.1 sp.2.2.2.1 pt ft.1 sr
  have bc := blockCompare α hα S.B (v 0) σ sp.2.2.2.1 gl sr fm
  have pw := power_lower sp lr
  have sq := squareBlocks α hα v S.B σ sp pw ft sr fm bc
  obtain ⟨p, c, t₀, hp, hc, hpw⟩ := pw
  have hev : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ p ≤ (fun n : ℕ => S.B n) n :=
    (eventually_ge_atTop ⌈t₀⌉₊).mono fun n hn => hpw n (Nat.ceil_le.mp hn)
  obtain ⟨w, d₀, ε, e, K, hε, hεd, hdw, h5e, -, -, cmp⟩ :=
    gaussianWindow (fun n : ℕ => S.B n) p c hp hc hev σ _ D hδ₀ hδ₀' pi mx₀ sv sq
  have hD : 0 < D := sv.1
  -- the curvature on every clock space
  have curv : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
      CurvatureBounds P (lineData v S.B N M) ν D := by
    intro Ω _ P _ N M hm
    obtain ⟨hv, sc, -, -, -, lb⟩ := localSupply α hα v S.B cv sp ft Ω P N M hm
    exact curvatureSupply α hα ν D hD wk Ω P (lineData v S.B N M) S.B hm hv sc
      (fun _ => rfl) dir (lb D ν wk)
  -- the doubling and the limit on one reference space
  obtain ⟨Ω, ms, P, mp, N, M, hm⟩ := bits_exist.{u} α
  have := mp
  obtain ⟨⟨g, rp⟩, -⟩ := tripleReader.{u} (v 0)
  have cb := curv Ω P N M hm
  obtain ⟨hX, hX', cp⟩ := comparedSupply α hα v S.B cv sp ft g rp Ω P N M hm σ sr D ν hD wk
    w d₀ ε e hε hεd hdw h5e (cmp ν wk)
  obtain ⟨r1, r2, fresh, far⟩ :=
    restrictedSupply α hα v S.B cv sp ft g rp Ω P N M hm D ν wk ε hε
  obtain ⟨δ, A, hδ1, hA, dbl⟩ := doubleCurvature D ε e hD hε h5e
    ((lineData v S.B N M).response P ν) S.B ((lineData v S.B N M).gainCov P ν)
    (responseOrderScale ph) cb.2.2 _ _ _ _ cp r1 r2 fresh far
  obtain ⟨c₁, C₁, hc₁, -, cube⟩ := cb.2.1
  obtain ⟨Λ, hΛ, lim⟩ := Dyadic.curvature_limit ((lineData v S.B N M).response P ν) S.B hc₁ hδ1 hA
    ((eventually_gt_atTop 0).mono sp.1) (cube.mono fun _ h => h.1) dbl
  -- the clauses
  have ra : ResponseAt.{u} α D Λ := responseAt_of wk curv hm
    (lim.congr fun j => by rw [(response_book cb (2 ^ j)).2.2])
  have fp := flatProfile_of hα sp.2.2.2.1 rc af3 sr
  have sv' := stepVarianceOf_of hδ₀ sr.2.1 sv
  have hv := physicalSpeed_of hα cv
  have qg := quadratic_gain hα hv
  exact ⟨bits_exist α, v, S.B, σ, hσ, D, Λ,
    ⟨fp, (profile_clauses sr).1, (profile_clauses sr).2, sv', hD, ra, hΛ, hv,
      fun t ht => ⟨sp.1 t ht, sp.2.2.2.2.1 t ht⟩, cube_order sp qg, qg⟩,
    fun D' h => stepVarianceAt_unique fp sv' h, fun Λ' h => responseAt_unique hD ra h,
    cv, sp, ft, sr, _, hδ₀, hδ₀', mx₀, sv⟩

end TetrominoDeposition.Goe
