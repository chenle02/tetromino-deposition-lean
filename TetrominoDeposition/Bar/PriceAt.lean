/-
Le Chen. The price formula of the upright bar at one fixed price, for every price. It holds at
almost every price by the cut identity; at a price below which such prices accumulate it
follows by dominated convergence, since a tie goes to the list and the majorant of the jumps
does not see the price. Edge-first contact, as in T:sh-order. Book, Chapter 20. The premises
are the statements of units 3, 7, 9, 11 and 13, by name.
-/
module

public import TetrominoDeposition.Bar.TieLimit
public import TetrominoDeposition.Bar.CutIdentity
public import TetrominoDeposition.Exchange.PriceIdentity.PriceTotal
public import TetrominoDeposition.Gaussian.FlatMixed.Moments

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical

namespace TetrominoDeposition.Bar

open Graphical Cell
open Exchange.PriceIdentity (tiePrices tiePrices_ae integrable_of_sq)
open Exchange.PriceIdentity.JumpMean (refs maj maj_nonneg maj_lintegral)

universe u

section Space

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {hor : Time} {l : Ordered.Offers} {good : Set Ω}

/-- There is a good set for every exponent. -/
lemma exists_goodSet (hN : Clocks P N) (ζ : ℝ) :
    ∃ good, Exchange.GoodSet P N (fun _ _ => true) ζ good := by
  have h : ∀ᵐ ω ∂P, Graphical.good (N ω) ∧ (∀ (a : ℤ) (q : ℚ), ¬ ring (N ω) a (q : ℝ).toNNReal) ∧
      (∀ a : ℤ, ¬ ring (N ω) a 0) ∧ ∀ (a : ℤ) (m : ℕ) (q : ℚ),
        ¬ ring (N ω) a ((m : ℝ) ^ (1 + ζ) - (q : ℝ)).toNNReal := by
    filter_upwards [search_event hN, ae_all_iff.2 fun a => ae_all_iff.2 fun q : ℚ =>
        quiet_at hN a (q : ℝ).toNNReal, ae_all_iff.2 fun a => quiet_at hN a 0,
      ae_all_iff.2 fun a => ae_all_iff.2 fun m : ℕ => ae_all_iff.2 fun q : ℚ =>
        quiet_at hN a ((m : ℝ) ^ (1 + ζ) - (q : ℝ)).toNNReal] with ω h1 h2 h3 h4
    exact ⟨h1.1, h2, h3, h4⟩
  obtain ⟨T, hT, hTm, hT0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hin (ω : Ω) (hω : ω ∈ Tᶜ) := not_not.1 fun h' => hω (hT h')
  exact ⟨Tᶜ, hTm.compl, compl_mem_ae_iff.2 hT0, fun ω hω => (hin ω hω).1,
    fun ω hω => (hin ω hω).2.1, fun ω hω => (hin ω hω).2.2.1, fun ω hω => (hin ω hω).2.2.2⟩

omit [IsProbabilityMeasure P] in
lemma clocks_translate (hN : Clocks P N) (d : ℤ) : Clocks P fun ω => shift d (N ω) :=
  ⟨(Measurable.of_eval fun i => measurable_pi_apply (i + d)).comp hN.1,
    hN.2.1.mono fun _ h i => h (i + d),
    hN.2.2.1.precomp (g := fun i => i + d) fun _ _ => add_right_cancel,
    fun i => hN.2.2.2.1 (i + d), fun i => hN.2.2.2.2 (i + d)⟩

/-- One integrable majorant of the jumps, for all cuts and all prices. -/
lemma jump_majorant (hN : Clocks P N) (hor : Time) (l : Ordered.Offers) :
    ∃ G : Ω → ℝ≥0∞, ∫⁻ ω, G ω ∂P ≠ ⊤ ∧ ∀ᵐ ω ∂P, ∀ r ≤ hor, ∀ bp : ℝ,
      ∑' a : ℤ, ENNReal.ofReal |jumpAt (N ω) r hor l bp a| ≤ G ω := by
  have hMC := Mix.all_marked hN
  have hq : (1 - (ENNReal.ofReal (Real.exp (-1)) : ℝ≥0∞)) ≠ 0 :=
    (tsub_pos_of_lt Exchange.PriceIdentity.qpos_lt_one).ne'
  have hm := fun a s => maj_lintegral hMC hor a s
  have hs (s : ℤ) : ∫⁻ ω, (∑' a : ℤ, ENNReal.ofReal (maj N hor a s ω)) ∂P ≠ ⊤ := by
    rw [lintegral_tsum fun a => (hm a s).1]
    refine ne_top_of_le_ne_top ?_ ((tsum_le_tsum fun a => (hm a s).2).trans
      (Exchange.PriceIdentity.tsum_ofReal_exp_le _ ?_ s))
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top (by norm_num) (ENNReal.inv_ne_top.2 hq))
    · have := (Real.exp_pos (Real.exp 8 * (24 * (hor : ℝ)))).le
      unfold Exchange.PriceIdentity.envK
      positivity
  refine ⟨fun ω => ENNReal.ofReal 4 *
    (∑ s ∈ refs l, ∑' a : ℤ, ENNReal.ofReal (maj N hor a s ω)), ?_, ?_⟩
  · rw [lintegral_const_mul'' _ (Finset.aemeasurable_fun_sum _ fun s _ =>
      AEMeasurable.tsum fun a => (hm a s).1),
      lintegral_finsetSum' _ fun s _ => AEMeasurable.tsum fun a => (hm a s).1]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.2 fun s _ => hs s)
  · filter_upwards [search_event hN] with ω hω r hr bp
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun a => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => maj_nonneg hor a s ω,
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (jump_maj hω.1 hω.2 hr l bp a)

/-- The density summed over the sites, at the age `r` of the cut. -/
lemma density_sites (hD : Measurable (barDens N good (hor : ℝ) l)) (bp : ℝ) :
    ∫⁻ o, ∫⁻ ω, barDens N good (hor : ℝ) l ((o, ω), bp) ∂P ∂Exchange.cuts 1 (hor : ℝ) =
      ∫⁻ r in Ioo (0 : ℝ) (hor : ℝ), ∫⁻ ω,
        (∑' z : ℤ, barDens N good (hor : ℝ) l ((((hor : ℝ) - r, z), ω), bp)) ∂P := by
  have hsec : Measurable fun o : Exchange.Cut =>
      ∫⁻ ω, barDens N good (hor : ℝ) l ((o, ω), bp) ∂P :=
    (hD.comp measurable_prodMk_right).lintegral_prod_right'
  unfold Exchange.cuts
  rw [lintegral_prod _ hsec.aemeasurable]
  simp only [ENNReal.ofReal_one, one_smul, lintegral_count]
  rw [Exchange.PriceIdentity.lintegral_reflect (hor : ℝ) fun t =>
    ∑' z : ℤ, ∫⁻ ω, barDens N good (hor : ℝ) l (((t, z), ω), bp) ∂P]
  refine lintegral_congr fun r => (lintegral_tsum fun z => ?_).symm
  have h : Measurable fun ω : Ω => (((((hor : ℝ) - r, z) : Exchange.Cut), ω), bp) :=
    (measurable_const.prodMk measurable_id).prodMk measurable_const
  exact (hD.comp h).aemeasurable

end Space

section Cut

variable {n : Counts} {r hor : Time} {l : Ordered.Offers} {bp : ℝ}

lemma tieGain_nonneg (z : ℤ) : 0 ≤ tieGain n r hor l bp z := by
  unfold tieGain
  dsimp only
  split_ifs <;> first | exact le_rfl | exact add_nonneg (le_max_right _ _) (le_max_right _ _)

/-- The gains are at most the jumps in absolute value. -/
lemma gains_le_jumps (hE : PassageExchange) (hn : good n) (hr : r ≤ hor)
    (hl : ∀ k : Fin l.size, l.site k < l.j) (hbp : bp ∉ tiePrices l) :
    ∑' z : ℤ, ENNReal.ofReal (tieGain n r hor l bp z) ≤
      ∑' a : ℤ, ENNReal.ofReal |jumpAt n r hor l bp a| := by
  obtain ⟨S, hoff, hsum⟩ := tieSum_of hE n hn r hor hr l hl bp
  dsimp only at hoff hsum
  rw [tsum_eq_sum (s := S) fun z hz => by rw [(hoff z hz).2.2, ENNReal.ofReal_zero],
    ← ENNReal.ofReal_sum_of_nonneg fun z _ => tieGain_nonneg z, ← hsum]
  simp only [tieFirst_eq hbp]
  refine le_trans (ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun a _ => le_abs_self _)) ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun a _ => abs_nonneg _]
  exact sum_le_tsum S

/-- The sum of the gains at a price is the limit of the sums just below it. -/
lemma gains_below (hn : good n) : Tendsto
    (fun b => ∑' z : ℤ, ENNReal.ofReal (tieGain n r hor l b z)) (𝓝[<] bp)
    (𝓝 (∑' z : ℤ, ENNReal.ofReal (tieGain n r hor l bp z))) := by
  have hA := finite_dA (r := r) (hor := hor) (l := l) hn
  have h0 (b : ℝ) : ∑' z : ℤ, ENNReal.ofReal (tieGain n r hor l b z) =
      ∑ z ∈ hA.toFinset, ENNReal.ofReal (tieGain n r hor l b z) :=
    tsum_eq_sum fun z hz => by
      rw [tieGain_off (not_not.1 fun h => hz (hA.mem_toFinset.2 h)), ENNReal.ofReal_zero]
  simp only [h0]
  exact tendsto_finsetSum _ fun z _ => ENNReal.tendsto_ofReal (tieGain_below hn z)

end Cut

section Mean

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

/-- The mean excess is continuous in the price. -/
lemma excess_continuous {X : Ω → ℝ} (hX : Integrable X P) :
    Continuous fun b : ℝ => ∫ ω, max (X ω - b) 0 ∂P := by
  have hi (b : ℝ) : Integrable (fun ω => max (X ω - b) 0) P :=
    (hX.sub (integrable_const b)).pos_part
  refine (LipschitzWith.mk_one fun b c => ?_).continuous
  rw [Real.dist_eq, ← integral_sub (hi b) (hi c)]
  have h := norm_integral_le_of_norm_le_const (μ := P) (C := dist b c)
    (f := fun ω => max (X ω - b) 0 - max (X ω - c) 0) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, Real.dist_eq]
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      rw [sub_sub_sub_cancel_left, abs_sub_comm])
  simpa using h

/-- The mean change of the base total is an increment of the mean excess. -/
lemma change_mean (hV : BaseChangeValue) (hR : BarScoreRead) (hS : BarScoreShift)
    (hL : BarClockLaw.{u, u}) (hQ : BarSquareInt.{u}) (hN : Clocks P N) (hor : Time)
    (A : Finset ℤ) (hA : A.Nonempty) (f : ℤ → ℝ) (j : ℤ) (hj : ∀ i ∈ A, i < j) :
    (∀ c : ℤ, Integrable (fun ω => Gaussian.offered A hA f (barScore (N ω) hor) -
      barScore (N ω) hor c) P) ∧
    ∀ b : ℝ, ∫ ω, baseChange (N ω) hor (Gaussian.FlatSide.experiment A hA f j) b ∂P =
      ∫ ω, max (Gaussian.offered A hA f (barScore (N ω) hor) -
        barScore (N ω) hor (j + 1) - b) 0 ∂P -
      ∫ ω, max (Gaussian.offered A hA f (barScore (N ω) hor) - barScore (N ω) hor j - b) 0 ∂P := by
  let G : ℤ → Counts → ℝ := fun c n => Gaussian.offered A hA f (barScore n hor) - barScore n hor c
  have hG (c : ℤ) : Measurable (G c) :=
    ((Gaussian.FlatProof.offered_measurable hA f).comp (Measurable.of_eval (hR.1 hor))).sub
      (hR.1 hor c)
  have hint {M : Ω → Counts} (hM : Clocks P M) (c : ℤ) : Integrable (fun ω => G c (M ω)) P :=
    integrable_of_sq ((hG c).comp hM.1) ((hQ A hA f hor c).2 Ω P M hM)
  have hM := clocks_translate hN (-1)
  refine ⟨hint hN, fun b => ?_⟩
  have hpos {M : Ω → Counts} (hM : Clocks P M) (c : ℤ) :
      Integrable (fun ω => max (G c (M ω) - b) 0) P :=
    ((hint hM c).sub (integrable_const b)).pos_part
  have hlaw : ∫ ω, max (G (j + 1) (shift (-1) (N ω)) - b) 0 ∂P =
      ∫ ω, max (G (j + 1) (N ω) - b) 0 ∂P :=
    hL Ω P N Ω P N hN hN (-1) (fun n => max (G (j + 1) n - b) 0)
      (((hG (j + 1)).sub measurable_const).max measurable_const)
  change _ = ∫ ω, max (G (j + 1) (N ω) - b) 0 ∂P - ∫ ω, max (G j (N ω) - b) 0 ∂P
  rw [← hlaw, ← integral_sub (hpos hM _) (hpos hN _)]
  refine integral_congr_ae ?_
  filter_upwards [search_event hN, search_event hM] with ω h1 h2
  have hf : barScore (shift (-1) (N ω)) hor = fun i => barScore (N ω) hor (i - 1) :=
    funext fun i => hS _ _ h1.1 h1.2 h2.1 h2.2 hor i
  have hv := hV (N ω) h1.1 h1.2 hor A hA f j hj b
  dsimp only at hv
  simp only [hv, G, hf, add_sub_cancel_right]

end Mean

/-- The formula at one price, for every price. -/
theorem barPriceAt_of (hC : BarCutIdentity.{u}) (hD : BarDensMeas.{u}) (hE : PassageExchange)
    (hV : BaseChangeValue) (hR : BarScoreRead) (hS : BarScoreShift) (hL : BarClockLaw.{u, u})
    (hQ : BarSquareInt.{u}) : BarPriceAt.{u} := by
  intro Ω _ P _ N hN hor A hA f j hj bp
  dsimp only
  obtain ⟨hint, hmean⟩ := change_mean hV hR hS hL hQ hN hor A hA f j hj
  set l := Gaussian.FlatSide.experiment A hA f j with hldef
  have hl : ∀ k : Fin l.size, l.site k < l.j := fun k => hj _ (A.orderIsoOfFin rfl k).2
  let U : ℝ → ℤ → ℝ := fun b i => ∫ ω, max (Gaussian.offered A hA f (barScore (N ω) hor) -
    barScore (N ω) hor i - b) 0 ∂P
  change U bp j ≤ U bp (j + 1) ∧ _ = ENNReal.ofReal (U bp (j + 1) - U bp j)
  have hmean' (b : ℝ) : ∫ ω, baseChange (N ω) hor l b ∂P = U b (j + 1) - U b j := hmean b
  rcases eq_or_ne hor 0 with rfl | h0
  · have h1 : U bp (j + 1) - U bp j = 0 := by
      rw [← hmean' bp]
      simp [baseChange]
    exact ⟨by linarith, by simp [h1]⟩
  have hpos : 0 < (hor : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h0)
  -- the horizon as a power of two
  set ζ : ℝ := Real.log hor / Real.log 2 - 1 with hζ
  have hH : ((2 : ℕ) : ℝ) ^ (1 + ζ) = hor := by
    rw [hζ, add_sub_cancel, Nat.cast_ofNat, Real.rpow_def_of_pos two_pos,
      mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne', Real.exp_log hpos]
  obtain ⟨good, hG⟩ := exists_goodSet hN ζ
  have hcut := hC Ω P N ζ good hN hG 2 two_pos l hl
  dsimp only at hcut
  rw [hH, Real.toNNReal_coe] at hcut
  obtain ⟨c, hc, hlim⟩ := exists_below (hcut.and (tiePrices_ae l)) bp
  have hdens : Measurable (barDens N good (hor : ℝ) l) := hD Ω N good hN.1 hG.1 hG.2.2.1 _ l
  -- the right side passes to the limit
  have hU : Tendsto (fun k => U (c k) (j + 1) - U (c k) j) atTop (𝓝 (U bp (j + 1) - U bp j)) := by
    have h (i : ℤ) : Tendsto (fun k => U (c k) i) atTop (𝓝 (U bp i)) :=
      ((excess_continuous (hint i)).tendsto bp).comp
        (hlim.mono_right nhdsWithin_le_nhds)
    exact (h _).sub (h _)
  refine ⟨sub_nonneg.1 (ge_of_tendsto' hU fun k => (hc k).1.1.trans_eq (hmean' _)), ?_⟩
  -- the left side passes to the limit
  obtain ⟨M, hMfin, hM⟩ := jump_majorant hN hor l
  let g : ℕ → ℝ → Ω → ℝ≥0∞ := fun k r ω =>
    ∑' z : ℤ, barDens N good (hor : ℝ) l ((((hor : ℝ) - r, z), ω), c k)
  have hgm (k : ℕ) : Measurable fun p : ℝ × Ω => g k p.1 p.2 := by
    refine Measurable.tsum fun z => ?_
    have h : Measurable fun p : ℝ × Ω =>
        (((((hor : ℝ) - p.1, z) : Exchange.Cut), p.2), c k) :=
      (((measurable_const.sub measurable_fst).prodMk measurable_const).prodMk
        measurable_snd).prodMk measurable_const
    exact hdens.comp h
  have hg (k : ℕ) (r : ℝ) (ω : Ω) (hω : ω ∈ good) :
      g k r ω = ∑' z : ℤ, ENNReal.ofReal (tieGain (N ω) r.toNNReal hor l (c k) z) := by
    refine tsum_congr fun z => ?_
    have e : (hor : ℝ) - ((hor : ℝ) - r) = r := by ring
    rw [tieGain_eq (hc k).2 ((hor : ℝ) - r) z]
    unfold barDens
    dsimp only
    rw [e, Real.toNNReal_coe]
    by_cases h : c k ∈ priceSet move (N ω) edgeMarks r.toNNReal hor l ((hor : ℝ) - r, z)
    · rw [ite_eq_left ⟨hω, h⟩, ite_eq_left h]
    · rw [ite_eq_right fun h' => h h'.2, ite_eq_right h, ENNReal.ofReal_zero]
  have hbound (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) hor) (k : ℕ) : g k r ≤ᵐ[P] M := by
    have hrh : r.toNNReal ≤ hor := Real.toNNReal_le_iff_le_coe.2 hr.2.le
    filter_upwards [hG.2.1, hM] with ω hω h
    rw [hg k r ω hω]
    exact (gains_le_jumps hE (hG.2.2.1 ω hω) hrh hl (hc k).2).trans (h _ hrh _)
  have hin (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) hor) : Tendsto (fun k => ∫⁻ ω, g k r ω ∂P) atTop
      (𝓝 (∫⁻ ω, ∑' z : ℤ, ENNReal.ofReal (tieGain (N ω) r.toNNReal hor l bp z) ∂P)) := by
    refine tendsto_lintegral_of_dominated_convergence' M
      (fun k => ((hgm k).comp measurable_prodMk_left).aemeasurable) (hbound r hr) hMfin ?_
    filter_upwards [hG.2.1] with ω hω
    simp only [hg _ r ω hω]
    exact (gains_below (hG.2.2.1 ω hω)).comp hlim
  have hout : Tendsto (fun k => ∫⁻ r in Ioo (0 : ℝ) hor, ∫⁻ ω, g k r ω ∂P) atTop
      (𝓝 (∫⁻ r in Ioo (0 : ℝ) hor,
        ∫⁻ ω, ∑' z : ℤ, ENNReal.ofReal (tieGain (N ω) r.toNNReal hor l bp z) ∂P)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun _ => ∫⁻ ω, M ω ∂P)
      (fun k => (hgm k).lintegral_prod_right'.aemeasurable) (fun k => ?_) ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact lintegral_mono_ae (hbound r hr k)
    · rw [setLIntegral_const, Real.volume_Ioo]
      exact ENNReal.mul_ne_top hMfin ENNReal.ofReal_ne_top
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact hin r hr
  rw [← restrict_Ioo_eq_restrict_Ioc]
  refine tendsto_nhds_unique hout ((ENNReal.tendsto_ofReal hU).congr fun k => ?_)
  rw [← hmean', ← (hc k).1.2]
  exact density_sites hdens (c k)

/-- The gain sees the list only through its arrivals and the site of the singleton. -/
lemma tieGain_congr {n : Counts} {r hor : Time} {l l' : Ordered.Offers}
    (hA : dA n edgeMarks r hor l = dA n edgeMarks r hor l') (hj : l.j = l'.j) (bp : ℝ) (z : ℤ) :
    tieGain n r hor l bp z = tieGain n r hor l' bp z := by
  have hJ : dJ n edgeMarks r hor l = dJ n edgeMarks r hor l' := by unfold dJ; rw [hj]
  unfold tieGain labAt uVal wVal fArr
  rw [hA, hJ]

/-- The increment of the excess function at every price. -/
theorem barExcessGain_of (h : BarPriceAt.{u}) : BarExcessGain.{u} := by
  intro Ω _ P _ N hN hor m hm a
  have h0 : ({0} : Finset ℤ).Nonempty := Finset.singleton_nonempty 0
  have hj : ∀ i ∈ ({0} : Finset ℤ), i < (m : ℤ) := fun i hi => by
    rw [Finset.mem_singleton.1 hi]; exact_mod_cast hm
  have h1 := h Ω P N hN hor {0} h0 (fun _ => 0) m hj a
  dsimp only at h1
  have hoff (Y : ℤ → ℝ) : Gaussian.offered {0} h0 (fun _ => 0) Y = Y 0 := by
    simp [Gaussian.offered]
  simp only [hoff] at h1
  have hA (n : Counts) (r : Time) : dA n edgeMarks r hor
      (Gaussian.FlatSide.experiment {0} h0 (fun _ => 0) m) =
      dA n edgeMarks r hor ⟨1, Nat.one_pos, fun _ => 0, fun _ => 0, m⟩ := by
    funext y
    unfold dA
    have hs (k : Fin (Gaussian.FlatSide.experiment {0} h0 (fun _ => 0) (m : ℤ)).size) :
        (Gaussian.FlatSide.experiment {0} h0 (fun _ => 0) (m : ℤ)).site k = 0 :=
      Finset.mem_singleton.1 (({0} : Finset ℤ).orderIsoOfFin rfl k).2
    simp only [hs]
    rfl
  simp only [fun n r z => tieGain_congr (hA n r) rfl a z] at h1
  unfold barExcess
  push_cast
  exact h1

end TetrominoDeposition.Bar
