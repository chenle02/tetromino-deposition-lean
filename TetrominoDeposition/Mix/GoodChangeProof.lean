/-
Le Chen. Steps 2 to 4 of L:mix-n-g02: a good change of colour near a
price pays with a chance that depends on the wait alone, less the time of the rough touches.
Book, Chapter 19 (E:mix-n-g02-5, E:mix-n-g02-7).
-/
module

public import TetrominoDeposition.Mix.NearTieLine
public import TetrominoDeposition.Mix.SetGainSplitProof

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace TetrominoDeposition.Mix

open Graphical
open Cell Cell.IncrementPrices Cell.Competition
open Ages (Diagram)

universe v

namespace NearTie

variable {S : Type v} [MeasurableSpace S] (X : Diagram S) {κ T : ℝ} {m : ℕ} {a : ℤ}

/-- Fatou for the failed waits of all large boxes. -/
theorem fail_boxes {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} (h : MarkedClocks α P N B) {y : ℤ}
    (hy : 1 ≤ y) (a : ℤ) (g : ℝ) (Δ r t : Time) {M : ℝ≥0∞}
    (hM : ∫⁻ s in Ioc (r:ℝ) (t:ℝ), P {ω | lineFail α (N ω) (B ω) t s.toNNReal y a g Δ} < M) :
    ∀ᶠ q : ℕ in atTop, P {ω | boxRows N B q ω ∈ failSet α Δ q y a g r t} ≤
      2 * ENNReal.ofReal α * M := by
  let E : ℕ → Set (ℝ × Ω) := fun q => {z | failTie α (Finset.Icc (-q : ℤ) q) y a g Δ t
    (fieldOf (N z.2) (B z.2)) z.1.toNNReal}
  have hE : ∀ q, MeasurableSet (E q) := fun q =>
    (((clocks_meas h).comp measurable_snd).prodMk
      (measurable_real_toNNReal.comp measurable_fst)) (failTie_set α _ y a g Δ t)
  let ν := (volume.restrict (Ioc (r:ℝ) (t:ℝ))).prod P
  have hT : MeasurableSet {z | ∃ᶠ q : ℕ in atTop, z ∈ E q} := by
    simp only [frequently_atTop, ofPred_forall, ofPred_exists]
    exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun q =>
      (MeasurableSet.const (q ≥ m)).inter (hE q)
  have hν : ν {z | ∃ᶠ q : ℕ in atTop, z ∈ E q} < M := by
    refine lt_of_le_of_lt ?_ hM
    rw [Measure.prod_apply hT]
    refine setLIntegral_mono' measurableSet_Ioc fun s hs => measure_mono_ae ?_
    filter_upwards [(depth_and_good h.1).2] with ω hω hf
    exact fail_line hω (Real.toNNReal_le_iff_le_coe.2 hs.2) hy hf
  filter_upwards [measure_often ν hE hν] with q hq
  refine (fail_price h hy q a g Δ r t).trans (mul_le_mul' le_rfl ?_)
  refine le_trans (le_of_eq ?_) hq.le
  rw [Measure.prod_apply (hE q)]
  rfl

/-- The sticky time is α times the physical time. -/
lemma sticky_time {f : ℝ → ℝ≥0∞} {c : ℝ} (hc : 0 < c) (u v : ℝ) :
    ENNReal.ofReal c * ∫⁻ s in Ioc (u/c) (v/c), f s = ∫⁻ r in Ioc u v, f (r/c) := by
  have hv := Real.smul_map_volume_mul_right (a := c⁻¹) (inv_ne_zero hc.ne')
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
  conv_lhs => rw [← hv]
  rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc, abs_of_pos (inv_pos.mpr hc),
    ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]
  have hm := lintegral_map_equiv (μ := (volume : Measure ℝ)) ((Ioc (u/c) (v/c)).indicator f)
    (MeasurableEquiv.mulRight₀ c⁻¹ (inv_ne_zero hc.ne'))
  refine hm.trans (lintegral_congr fun r => ?_)
  change (Ioc (u/c) (v/c)).indicator f (r * c⁻¹) = (Ioc u v).indicator (fun r => f (r/c)) r
  rw [← div_eq_mul_inv]
  have e : r/c ∈ Ioc (u/c) (v/c) ↔ r ∈ Ioc u v := by
    rw [mem_Ioc, mem_Ioc, div_lt_div_iff_of_pos_right hc, div_le_div_iff_of_pos_right hc]
  by_cases hr : r ∈ Ioc u v
  · rw [indicator_of_mem hr, indicator_of_mem (e.2 hr)]
  · rw [indicator_of_notMem hr, indicator_of_notMem (mt e.1 hr)]

/-- The physical time of the failures on the line. -/
def failTime (κ T : ℝ) (m : ℕ) (a : ℤ) : ℝ≥0∞ :=
  ∫⁻ s in Ioc (X.physical (T/2) : ℝ) (X.physical T : ℝ),
    X.law {ω | lineFail X.α (X.N ω) (X.B ω) (X.physical T) s.toNNReal m a (1/√(X.α:ℝ))
      (X.physical κ)}

lemma failTime_lt : failTime X κ T m a < ⊤ := by
  refine lt_of_le_of_lt (lintegral_mono fun _ => prob_le_one) ?_
  rw [lintegral_one, Measure.restrict_apply_univ, Real.volume_Ioc]
  exact ENNReal.ofReal_lt_top

/-- E:mix-n-g02-7: the failures cost at most the sticky time of the rough touches. -/
lemma failTime_le (hκ : 0 < κ) (hT : 2*κ ≤ T) : ENNReal.ofReal X.α * failTime X κ T m a ≤
    ∫⁻ r in Ioc (T/2) T, X.law (roughTouch X κ T r m a) := by
  rw [failTime, physical_cast X (by linarith), physical_cast X (by linarith),
    sticky_time X.pos (T/2) T]
  refine setLIntegral_mono' measurableSet_Ioc fun r hr => measure_mono_ae ?_
  filter_upwards [(depth_and_good X.clocks.1).2] with ω hω hf
  exact rough_of_fail X hω.1 hκ (by linarith [hr.1]) hf

/-- The good changes pay, for a bound on the failures. -/
theorem pay_change (hκ : 0 < κ) (hκ1 : κ < 1/4) (hT : 2*κ ≤ T) (hm : 1 ≤ m) {M : ℝ}
    (hM : failTime X κ T m a < ENNReal.ofReal M) :
    payRate κ * (X.law.real (meetNear X T m a) - 2 * X.α * M) ≤ callGain X T m a := by
  have hM0 : 0 < M := ENNReal.ofReal_pos.mp (bot_le.trans_lt hM)
  have hy : (1:ℤ) ≤ m := by exact_mod_cast hm
  have hp := payRate_pos hκ
  have h := X.clocks
  have hd : 0 ≤ √(X.α:ℝ) := Real.sqrt_nonneg _
  set t := X.physical T with ht
  set r := X.physical (T/2) with hr
  set Δ := X.physical κ with hΔd
  have hΔ : (X.α:ℝ) * Δ = κ := back_physical X hκ.le
  have hΔr : Δ ≤ r :=
    Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right (by linarith) X.pos.le)
  let F := fun q => X.law.real {ω | boxRows X.N X.B q ω ∈
    failSet X.α Δ q m a (1/√(X.α:ℝ)) r t}
  have hF : ∀ᶠ q : ℕ in atTop, F q ≤ 2 * X.α * M := by
    filter_upwards [fail_boxes h hy a (1/√(X.α:ℝ)) Δ r t hM] with q hq
    refine ENNReal.toReal_le_of_le_ofReal (by have := X.α.2.1; positivity) (hq.trans_eq ?_)
    rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by have := X.α.2.1; positivity)]
  have hl := ((safe_limit h t hy 0 (a:ℝ)).const_mul √(X.α:ℝ)).add (exit_prob h t m 0)
  rw [add_zero] at hl
  have hmx : Tendsto (fun q => payRate κ * max (F q) (2 * X.α * M)) atTop
      (𝓝 (payRate κ * (2 * X.α * M))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hF] with q hq
    rw [max_eq_right hq]
  have key := payment_limit (P := X.law) (A := meetNear X T m a)
    (E := fun q => {ω | boxRows X.N X.B q ω ∈ changeSet q m a (1/√(X.α:ℝ)) r t})
    hp.le (hl.add hmx) ?_ fun q => ?_
  · have e : callGain X T m a = √(X.α:ℝ) * (hinge X.law X.N X.B t ((m:ℤ)+1) 0 a -
        hinge X.law X.N X.B t m 0 a) := by
      rw [gain_scaled, tieCost]; rfl
    rw [mul_sub, e]; linarith
  · filter_upwards [(depth_and_good h.1).2] with ω hω hF
    filter_upwards [change_of_meeting X hω (by linarith) hm hF] with q hq
    obtain ⟨p,hp⟩ := hq
    exact ⟨p,(hp.congr (fun i hi => (fill_count hi).symm) fun k hk => (fill_mark hk).symm).1⟩
  · have g := good_change_box (t := t) h X.pos hκ hκ1 hΔ hy hΔr (a:ℝ) q
    have g' : X.law.real {ω | boxRows X.N X.B q ω ∈ changeSet q m a (1/√(X.α:ℝ)) r t} ≤
        X.law.real {ω | boxRows X.N X.B q ω ∈ changeSet q m a (1/√(X.α:ℝ)) r t \
          failSet X.α Δ q m a (1/√(X.α:ℝ)) r t} + F q := by
      refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
      by_cases hs : boxRows X.N X.B q ω ∈ failSet X.α Δ q m a (1/√(X.α:ℝ)) r t
      · exact Or.inr hs
      · exact Or.inl ⟨hω,hs⟩
    calc _ ≤ payRate κ * (_ + F q) := mul_le_mul_of_nonneg_left g' hp.le
      _ = _ := mul_add _ _ _
      _ ≤ _ := add_le_add g (mul_le_mul_of_nonneg_left (le_max_left _ _) hp.le)

end NearTie

open NearTie

/-- Steps 2 to 4 of L:mix-n-g02. -/
theorem goodChangeGain : GoodChangeGain.{v} := by
  intro κ hκ hκ1
  have hp := payRate_pos hκ
  refine ⟨payRate κ,hp,fun S _ X T _ hT m hm a => ?_⟩
  set I := failTime X κ T m a with hI
  have hIt : I ≠ ⊤ := (failTime_lt X).ne
  have hα : (0:ℝ) < X.α := X.pos
  have key : payRate κ * X.law.real (meetNear X T m a) ≤
      callGain X T m a + payRate κ * (2 * (X.α * I.toReal)) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let δ : ℝ := ε / (payRate κ * (2 * X.α))
    have hδ : 0 < δ := by positivity
    have h1 := pay_change X (a := a) hκ hκ1 hT hm (M := I.toReal + δ) (by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hδ.le, ENNReal.ofReal_toReal hIt]
      exact ENNReal.lt_add_right hIt (ENNReal.ofReal_pos.mpr hδ).ne')
    have h2 : payRate κ * (2 * X.α) * δ = ε := by
      simp only [δ]; field_simp
    linarith
  have h3 : ENNReal.ofReal (payRate κ * (2 * (X.α * I.toReal))) =
      ENNReal.ofReal (payRate κ) * (2 * (ENNReal.ofReal X.α * I)) := by
    rw [ENNReal.ofReal_mul hp.le, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul hα.le,
      ENNReal.ofReal_toReal hIt, ENNReal.ofReal_ofNat]
  calc ENNReal.ofReal (payRate κ) * X.law (meetNear X T m a)
      = ENNReal.ofReal (payRate κ * X.law.real (meetNear X T m a)) := by
        rw [ENNReal.ofReal_mul hp.le, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ ENNReal.ofReal (callGain X T m a + payRate κ * (2 * (X.α * I.toReal))) :=
        ENNReal.ofReal_le_ofReal key
    _ ≤ ENNReal.ofReal (callGain X T m a) +
          ENNReal.ofReal (payRate κ) * (2 * (ENNReal.ofReal X.α * I)) := by
        rw [← h3]; exact ENNReal.ofReal_add_le
    _ ≤ _ := by gcongr; exact failTime_le X hκ hT

end TetrominoDeposition.Mix
