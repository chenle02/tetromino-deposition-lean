/-
Le Chen. Anchor transfer with the stated exponent. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.AnchorMixedTransfer.Compare
public import TetrominoDeposition.Cell.Bits

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace TetrominoDeposition.Sh

open Graphical Transfer

universe u

/-- Q10's speed and inverse are used only at the common speed and positive
times. Its law is identified through convergence, without a uniqueness input. -/
lemma Transfer.gradient_input {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts} (hN : Clocks P N)
    (q10 : AnchorInverseScale.{u}) {g b : ℝ → ℝ} (hg : FlatComparison.Speed.{u} g)
    (hb : AnchorInverse g b) {σ : Gaussian.Law}
    (hs : AnchorAttains.{u} 0 σ) (hc : CommonPast.{u} 0 σ) :
    ∃ A s₀ : ℝ, 0 < A ∧ 0 < s₀ ∧
      ∀ N' : Ω → Counts, Clocks P N' → AnchorGradientBound P N' σ b A s₀ := by
  obtain ⟨g', b', hb', A, _, s₀, hA, _, hs₀, _, _, ν, hν, _, hνc, he⟩ := q10
  have eg : g' = g := (he Ω P N hN).1.symm.trans (hg Ω P N hN)
  subst g'
  have eν := law_eq hN hν hνc hs hc
  subst ν
  refine ⟨A, s₀, hA, hs₀, ?_⟩
  intro N' hn t ht
  have ht' := hs₀.trans_le ht
  have eq : b' t = b t := (hb.1 t ht').2.2 _ (hb'.1 t ht').1 (hb'.1 t ht').2.1
  simpa only [eq] using (he Ω P N' hn).2.2 t ht

/-- The flat comparison and the lower scale ratio are the premises in
AnchorMixedTransfer. Q9 supplies the fourth moments and Q10 the bond errors. -/
theorem anchorMixedTransfer (q9 : AnchorSpatialMoments.{u}) (q10 : AnchorInverseScale.{u}) :
    AnchorMixedTransfer.{u} := by
  intro g b hg hb p R t₀ hp hR ht₀ low a ζ x ha hz _ hx flat σ hs hc δ
  have hd : 0 < δ := lt_min hx (lt_min (by positivity) (lt_min (by norm_num) (by positivity)))
  have dx : δ ≤ x := min_le_left _ _
  have da : δ ≤ a/2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have dhp : δ ≤ min (1/2) (p*ζ/3) := le_trans (min_le_right _ _) (min_le_right _ _)
  have dh := dhp.trans (min_le_left _ _)
  have dp := dhp.trans (min_le_right _ _)
  refine ⟨hd, dh, ?_⟩
  let _ := hs.1
  obtain ⟨Ω, _, P, _, N, _, hm⟩ := Cell.bits_exist.{u} 1
  have hN : Clocks P N := hm.1
  obtain ⟨A, s₀, hA, hs₀, bond⟩ := gradient_input hN q10 hg hb hs hc
  obtain ⟨c, _, _, hc', _, _, _, hF, hPr, _⟩ := q9.1
  have prof := profile_input hs hc hc' hPr
  obtain ⟨K, hK, h4⟩ := Gaussian.Transfer.fourth_profile prof
  obtain ⟨L, hL, hf⟩ := flat_fourth hN hF
  obtain ⟨C, m₀, hC, hm₀, est⟩ := flat
  have hr := zero_lt_one.trans_le hR
  let scaleCoeff := 1/(R*(C^δ)^2)
  have hl : 0 < scaleCoeff := by unfold scaleCoeff; positivity
  apply Gaussian.Transfer.all_sizes (C := 2*A/scaleCoeff + 4*(K+L) + C*(2*C^δ+1))
    prof hK (by positivity) hd h4
  filter_upwards [eventually_ge_atTop m₀,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (C * (t₀+s₀))] with m hm hbig
  intro test
  have hm1 := hm₀.trans hm
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm1
  let n := ⌈FlatComparison.duration g m⌉₊
  let t := Gaussian.FlatProof.horizonOf ζ n
  obtain ⟨_, _, hbn, _, hmn, htest⟩ := est m hm
  have hn : t₀+s₀ ≤ (n : ℝ) := le_of_mul_le_mul_left (hbig.trans hmn) hC
  have hnt : t₀ ≤ (n : ℝ) := by linarith only [hn, hs₀]
  have hn1 := ht₀.trans hnt
  obtain ⟨hnt', hscale⟩ := horizon_scale hb hR low hz hC hd dp hm' hn1 hnt hmn hbn
  have ht : s₀ ≤ (t : ℝ) := (show s₀ ≤ (n : ℝ) by linarith only [hn, ht₀]).trans hnt'
  have ht' : 0 < t := hs₀.trans_le ht
  refine compare_test hN hs bond t ht hm1 hK hL hl hA hd hscale (h4 m hm1) (hf t ht' m hm1)
    test ?_
  have he := (htest Ω P N hN test.k test.low test.high test.I test.ne test.sub
    test.f test.zero).2
  exact he.trans ((mul_le_mul_of_nonneg_left (gap_rate hC hm' hn1 hmn hd dx da dh)
    (by positivity : 0 ≤ C*m)).trans_eq (by ring))

end TetrominoDeposition.Sh
