/-
Le Chen. T:sh-order, I15b. The stationary mixed moment. Book, Chapter 20. The exponent
calculation follows Sh/AnchorMixedTransferClosure.lean.
-/
module

public import TetrominoDeposition.Sh.UprightMixedProofOffers
public import TetrominoDeposition.Cell.Bits

@[expose] public section
noncomputable section

open MeasureTheory Filter Set

namespace TetrominoDeposition.Sh

open Graphical UprightTransfer

universe u

/-- Use the sum estimate of I15a. Its scale comparison m ≤ C n makes
both time thresholds valid eventually, including the separate I9 threshold. -/
theorem UprightTransfer.rate (h8 : Upright.FlatMoments.{u})
    (S : Shells.Variables.Scales) (g : ℝ → ℝ) (ph : S.Physical g)
    (ζ a x : ℝ) (hz : ζ ∈ Ioo (0 : ℝ) (1/2)) (ha : 0 < a) (hx : 0 < x)
    (flat : Upright.FlatSubtraction.Estimate.{u} S g ζ a x)
    (σ : Gaussian.Law) (hs : Upright.Equilibrium.Attains.{u} 0 σ)
    (hc : Upright.Tilts.CommonPast.{u} 0 σ) (h9 : Upright.BondComparison.{u} S.B σ) :
    let δ := min x (min (a / 2) (min (1 / 2) (S.a * ζ / 3)))
    0 < δ ∧ δ ≤ 1 / 2 ∧ Gaussian.Mixed σ δ := by
  intro δ
  have hp := ph.a_pos
  have hζ := hz.1
  have hd : 0 < δ := lt_min hx (lt_min (by positivity) (lt_min (by norm_num) (by positivity)))
  have dx : δ ≤ x := min_le_left _ _
  have da : δ ≤ a/2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have dhp : δ ≤ min (1/2) (S.a*ζ/3) := le_trans (min_le_right _ _) (min_le_right _ _)
  have dh := dhp.trans (min_le_left _ _)
  have dp := dhp.trans (min_le_right _ _)
  refine ⟨hd, dh, ?_⟩
  let _ := hs.1
  obtain ⟨Ω, _, P, _, N, _, hm⟩ := Cell.bits_exist.{u} 1
  have hN : Clocks P N := hm.1
  obtain ⟨A, s₀, hA, hs₀, bo⟩ := h9
  have bond : ∀ N' : Ω → Counts, Clocks P N' → Origin P N' σ S.B A s₀ :=
    fun N' hn => bo Ω P N' hn
  obtain ⟨K₀, hF⟩ := flat_moments hN h8
  have stat := stationary_moments hN hs hc hF
  obtain ⟨K, hK, hstat⟩ := Gaussian.fourth_oscillation (Cell.spatialOscillation.{u}.2.1 K₀ σ stat)
  have h4 : ∀ m : ℕ, 1 ≤ m → Gaussian.Transfer.Fourth σ id m K :=
    fun m hm => ⟨aemeasurable_id, (hstat m hm 0).1, (hstat m hm 0).2⟩
  obtain ⟨L, hL, hf⟩ := flat_fourth hN hF
  obtain ⟨_, C, _, hC, est⟩ := flat
  have hr := zero_lt_one.trans_le ph.R_ge
  let scaleCoeff := 1/(S.R*(C^δ)^2)
  have hl : 0 < scaleCoeff := by unfold scaleCoeff; positivity
  apply all_lengths (C := 2*A/scaleCoeff + 4*(K+L) + C*(2*C^δ+1))
    hs hK (by positivity) hd h4
  filter_upwards [est, eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (C * (S.t₀+s₀))]
    with m hest hm1 hbig
  intro test
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm1
  let n := ⌈Upright.FlatSubtraction.duration g m⌉₊
  let t := Gaussian.FlatProof.horizonOf ζ n
  obtain ⟨_, _, hbn, _, _, _, hmn, _, _, htest⟩ := hest
  have hn : S.t₀+s₀ ≤ (n : ℝ) := le_of_mul_le_mul_left (hbig.trans hmn) hC
  have hnt : S.t₀ ≤ (n : ℝ) := by linarith only [hn, hs₀]
  have hn1 := ph.t₀_ge.trans hnt
  obtain ⟨hnt', hscale⟩ := horizon_scale ph.pos ph.R_ge (fun s t hs ht => (ph.ratios s t hs ht).1)
    hζ hC hd dp hm' hn1 hnt hmn hbn
  have ht : s₀ ≤ (t : ℝ) := (show s₀ ≤ (n : ℝ) by linarith only [hn, ph.t₀_ge]).trans hnt'
  have ht' : 0 < t := (zero_lt_one.trans_le hs₀).trans_le ht
  refine compare_test hN hs hc bond t ht hm1 hK hL hl hA hd hscale (h4 m hm1) (hf t ht' m hm1)
    test ?_
  have he := ((htest Ω P N hN test.I test.ne test.sub test.f test.zero).2
    test.k test.low test.high).2
  exact he.trans ((mul_le_mul_of_nonneg_left (gap_rate hC hm' hn1 hmn hd dx da dh)
    (by positivity : 0 ≤ C*m)).trans_eq (by ring))

/-- I15b. Identify the witness of I9 with the supplied pinned law by
the common flat limit, then use that law throughout the comparison. -/
theorem uprightMixedTransfer : UprightMixedTransfer.{u} := by
  refine ⟨UprightTransfer.rate, ?_⟩
  rintro h8 S g ph ζ a hz ha ⟨x, hx, flat⟩ ⟨ν₀, hν₀, pν₀, h9⟩ ν hν pν
  obtain ⟨Ω, _, P, _, N, _, hm⟩ := Cell.bits_exist.{u} 1
  have e := law_eq hm.1 hν₀ pν₀ hν pν
  subst ν₀
  exact ⟨_, UprightTransfer.rate h8 S g ph ζ a x hz ha hx flat ν hν pν h9⟩

end TetrominoDeposition.Sh
