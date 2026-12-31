/- Le Chen. I5, the gain rate, Chapter 20. Adapted from SQ1 Q6, Sh/Tests/RateBase.lean. -/
module

public import TetrominoDeposition.Sh.UprightRate.Cut
import TetrominoDeposition.Sh.AnchorProof
import TetrominoDeposition.Cell.PowerSegmentNumbers
import TetrominoDeposition.Cell.Bits

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Gain

open Graphical BarTest
open Cell (Window initialWindow moveWindow)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

open Cell.Rate (Gains costOf rateOf)

/-- E:sh-equilibrium-3 at a fixed positive fraction of the duration.
The cutoff can depend on the fraction, the two constants cannot. -/
lemma linear_tail (hg : Growth.Concentration.{u}) (hn : Clocks P N) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ b : ℝ, 0 < b → b ≤ 1 →
      ∀ᶠ m : ℕ in atTop,
        P.real {ω | b * m / 2 < |free (N ω) m 0 - m * Growth.speed P N 0|} ≤
          C * Real.exp (-(c * b^2 * m)) := by
  obtain ⟨C,c,hC,hc,H⟩ := hg 0 le_rfl
  refine ⟨C,c/8,hC,by positivity,?_⟩
  intro b hb hb1
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
    (show 0 < b^4 by positivity)
  filter_upwards [ht.eventually (eventually_ge_atTop (1024 * C^4)),eventually_ge_atTop 1]
    with m hm h1
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast h1
  have ha := (H Ω P N hn 0 (by simp) m).2.2 0 (b * m / 2)
  simp only [NNReal.coe_natCast] at ha
  have hbias := not_lt.mp (show ¬ b^4 * m < 1024 * C^4 from not_lt.mpr hm)
  refine (ha (by by_contra hh; exact (Cell.Traced.bias_small hC hb hm' hh).not_ge hbias)).trans ?_
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [Real.exp_le_exp,neg_le_neg_iff]
  exact (show c/8*b^2*m = c*(b^2*m/8) by ring).le.trans
    (mul_le_mul_of_nonneg_left (Cell.Traced.tail_min hb hb1 hm') hc.le)

lemma gain_pos (hn : Clocks P N) (b : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    0 < gainProb P N b m := by
  let K := ⌈4/3 * ((Growth.speed P N 0 + b) * m)⌉₊
  have hlaw := hn.2.2.2.2 0 0 (m : Time) bot_le
  have hp : 0 < P.real {ω | N ω 0 (m : Time) - N ω 0 0 = K} := by
    have e : P {ω | N ω 0 (m : Time) - N ω 0 0 = K} = poissonMeasure ((m : Time) - 0) {K} := by
      rw [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable
        (measurableSet_singleton K)]
      rfl
    rw [measureReal_def, e]
    exact poissonMeasure_real_singleton_pos K (by simpa using (show 0 < m by omega))
  refine hp.trans_le (Cell.real_event_le ?_)
  filter_upwards [Anchor.anchorReader.2 Ω P N hn,hn.2.1] with ω hω hreg hmem
  have he : N ω 0 (m : Time) - N ω 0 0 = K := hmem
  rw [(hreg 0).1, Nat.sub_zero] at he
  have ht := stay_score hω.1 m 0
  rw [he] at ht
  have hk := Nat.le_ceil (4/3 * ((Growth.speed P N 0 + b) * m))
  change (Growth.speed P N 0 + b) * m ≤ free (N ω) m 0
  linarith only [ht,hk]

lemma gain_family (h : UprightGrowth.{u}) (hn : Clocks P N) :
    Gains (gainProb P N) where
  pos := gain_pos hn
  le_one _ _ := measureReal_le_one
  anti b b' m hb := measureReal_mono (fun ω hω =>
    (mul_le_mul_of_nonneg_right (add_le_add_right hb (Growth.speed P N 0))
      (Nat.cast_nonneg m)).trans hω) (measure_ne_top _ _)
  cat := by
    intro b b' m m' hm hm'
    have hmr : (0 : ℝ) < m := by exact_mod_cast hm
    have hmr' : (0 : ℝ) < m' := by exact_mod_cast hm'
    let v := Growth.speed P N 0
    have hc := gain_cat hn m m' ((v + b) * m) ((v + b') * m')
    have e : (v + b) * m + (v + b') * m' =
        (v + (b * m + b' * m') / (m + m')) * ((m + m' : ℕ) : ℝ) := by
      push_cast
      field_simp
      ring
    rw [e, ← Nat.cast_add (R := Time)] at hc
    unfold gainProb
    rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (measure_ne_top _ _) hc
  ord := by
    intro e he
    let b := min e 1
    have hb : 0 < b := lt_min he zero_lt_one
    obtain ⟨C,c,_,hc,H⟩ := linear_tail h.2.2 hn
    have ht : Tendsto (fun m : ℕ => C * Real.exp (-(c * b^2 * m))) atTop (𝓝 (C * 0)) :=
      Tendsto.const_mul C (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < c * b^2)))
    filter_upwards [ht.eventually_lt_const (by norm_num : C * 0 < 1 / 2),H b hb (min_le_right _ _)]
      with m hm htail
    have cover : 1 ≤ gainProb P N (-e) m +
        P.real {ω | b * m / 2 < |free (N ω) m 0 - m * Growth.speed P N 0|} := by
      unfold gainProb
      refine le_trans ?_ (measureReal_union_le _ _)
      rw [← probReal_univ (μ := P)]
      refine measureReal_mono (fun ω _ => ?_) (measure_ne_top _ _)
      simp only [mem_union,mem_ofPred_eq]
      by_cases hy : (Growth.speed P N 0 + -e) * m ≤ free (N ω) m 0
      · exact .inl hy
      refine .inr (lt_of_lt_of_le ?_ (neg_le_abs _))
      have hbe : b / 2 ≤ e := (half_le_self hb.le).trans (min_le_left _ _)
      linarith only [not_le.mp hy,mul_le_mul_of_nonneg_right hbe (Nat.cast_nonneg (α := ℝ) m)]
    linarith only [cover,htail,hm]

theorem rateBase (h : UprightGrowth.{u}) : ∃ I : ℝ → ℝ, RateFacts.{u} I := by
  obtain ⟨S, mS, Q, hQ, M, _, g⟩ := Cell.bits_exist.{u} 1
  have G := gain_family h g.1
  obtain ⟨C,c,hC,hc,H⟩ := linear_tail h.2.2 g.1
  refine ⟨rateOf (gainProb Q M), ?_, G.rate_zero, fun x _ y _ hxy => G.rate_mono hxy,
    G.rate_convex.subset (subset_univ _) (convex_Ici 0), c,hc,?_⟩
  · intro Ω _ P _ N hn b _
    obtain ⟨v,hv,_⟩ := h.2.1
    have hv' : Growth.speed P N 0 = Growth.speed Q M 0 :=
      ((hv.2.2.2 Ω P N hn).1 0).trans ((hv.2.2.2 S Q M g.1).1 0).symm
    have e (m : ℕ) : gainProb P N b m = gainProb Q M b m := by
      unfold gainProb
      rw [hv', measureReal_def, measureReal_def]
      exact congrArg ENNReal.toReal ((score_law hn g.1 m).measure_mem_eq
        (measurableSet_Ici (a := (Growth.speed Q M 0 + b) * m)))
    have ec : (fun m => BarTest.cost P N b m) = costOf (gainProb Q M) b := by
      funext m
      simp only [BarTest.cost,costOf,e]
    refine ⟨gain_pos hn b,?_⟩
    rw [ec]
    exact G.limit b
  · intro b hb hb1
    have lim := (G.limit b).2
    have l₂ : Tendsto (fun m : ℕ => Real.log C / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    have l₃ := lim.add l₂
    rw [add_zero] at l₃
    refine ge_of_tendsto l₃ ?_
    filter_upwards [H b hb hb1,eventually_ge_atTop 1] with m hm h1
    have hmr : (0 : ℝ) < m := by exact_mod_cast h1
    have ht : gainProb Q M b m ≤ C * Real.exp (-(c * b^2 * m)) := by
      refine le_trans ?_ hm
      refine measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)
      have hy : (Growth.speed Q M 0 + b) * m ≤ free (M ω) m 0 := hω
      exact (show b * m / 2 < free (M ω) m 0 - m * Growth.speed Q M 0 by
        linarith only [hy,mul_pos hb hmr]).trans_le (le_abs_self _)
    have hl := Real.log_le_log (G.pos b m h1) ht
    rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
    simp only [costOf]
    rw [show -(Real.log (gainProb Q M b m) / m) + Real.log C / m =
      (Real.log C - Real.log (gainProb Q M b m)) / m by ring, le_div_iff₀ hmr]
    linarith

end TetrominoDeposition.Sh.Upright.Gain
