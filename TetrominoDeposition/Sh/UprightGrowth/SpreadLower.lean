/-
Le Chen. I1. Book, Chapter 20. Adapted for move reward 3/4 from Sh/SpreadLower.
-/
module
public import TetrominoDeposition.Sh.UprightGrowth.SpreadLaws
public import TetrominoDeposition.Sh.UprightGrowth.RingGain

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Topology NNReal

namespace TetrominoDeposition.Sh.Upright.Growth

open Graphical Cell

universe u

/-! ### Distance one. The first three lemmas adapt Sh/AnchorRing. -/
section
variable {n : Counts} {h : Profile ℝ} {a s t : Time} {i : ℤ}

lemma run_semi (hn : good n) (hsa : s ≤ a) (hat : a ≤ t) :
    run (3/4) n full s h t = run (3/4) n full a (run (3/4) n full s h a) t :=
  ((pathMaxima (3/4) move_mem).2 n hn full).1.2.1 s a t hsa hat h

lemma run_ge (hn : good n) (hst : s ≤ t) (h : Profile ℝ) (y : ℤ) :
    h y ≤ run (3/4) n full s h t y := by
  obtain ⟨-, h0, hb, hm⟩ := ((pathMaxima (3/4) move_mem).2 n hn full).2 s t hst y
  obtain ⟨v, hv⟩ := WithBot.ne_bot_iff_exists.mp
    (ne_bot_of_gt ((WithBot.bot_lt_coe (0 : ℝ)).trans_le h0))
  obtain ⟨cs, hc⟩ := (((hb y).2.1 v).mp hv.symm).1
  rw [← hv, ← WithBot.coe_zero, WithBot.coe_le_coe] at h0
  exact (le_add_of_nonneg_right h0).trans ((hm h).2 ⟨y, v, cs, hc, rfl⟩)

/-- A ring at i in (a,t] leaves the anchor at i at least 3/4 above both anchors of column i. -/
lemma ring_rise (hn : good n) (h : Profile ℝ) (hc : n i a < n i t) :
    3/4 + max (h (i-1)) (h i) ≤ run (3/4) n full a h t i := by
  let r := arrival n i t (n i a)
  have har : a < r := before_arrival hn.1 hc le_rfl
  have hrt : r ≤ t := arrival_horizon n i t (n i a)
  let H := run (3/4) n full a h
  have sol := (((pathMaxima (3/4) move_mem).2 n hn full).1.1 a h).1
  have jump := sol.2.2.2 r har i (cell true) ⟨(arrival_spec hn.1 hc).1, rfl⟩ 0
    (by simp [(cell_data true).1])
  have low (c : ℤ) : h (i+c) ≤ leftLim (fun q => H q (i+c)) r := by
    have hb := nhdsLT_neBot_of_exists_lt ⟨a, har⟩
    refine ge_of_tendsto (tendsto_leftLim_of_tendsto ((sol.2.1 (i+c)).tendsto_nhdsLT r)) ?_
    filter_upwards [Ioo_mem_nhdsLT har] with q hq using run_ge hn hq.1.le h _
  have e := ((wordLaw (3/4) move_mem).1 true (fun c => leftLim (fun q => H q (i+c)) r))
  simp only [ite_true] at e
  have l0 := low 0
  have l1 := low (-1)
  have k : 3/4 + max (h (i-1)) (h i) ≤ H r i := by
    have q : H r i = step (3/4) (cell true) 0 (fun c => leftLim (fun q => H q (i+c)) r) := by
      rw [add_zero] at jump
      exact jump
    rw [q, e]
    rw [add_zero] at l0
    rw [← sub_eq_add_neg] at l1
    rw [add_comm, ← max_add_add_right]
    refine max_le (le_max_of_le_right (le_max_of_le_left ?_)) (le_max_of_le_left ?_)
    · rw [← sub_eq_add_neg]; gcongr
    · rw [add_zero]; linarith
  refine k.trans ?_
  have q := run_ge hn hrt (H r) i
  rwa [← run_semi hn har.le hrt] at q

end

/-- An anchor without a ring in (a,t] keeps its value. -/
lemma run_silent {n : Counts} (hn : good n) {a t : Time} (hat : a ≤ t) {i : ℤ}
    (hc : n i t = n i a) (h : Profile ℝ) : run (3/4) n full a h t i = h i := by
  have q : ∀ s ∈ Ioc a t, ¬cover n (marks full) i s := by
    rintro s ⟨hs, hst⟩ ⟨j, g, ⟨hr, hg⟩, hm⟩
    have e : g = cell true := hg.symm
    rw [e, (cell_data true).1, Finset.mem_singleton, sub_eq_zero] at hm
    subst hm
    have mono := (hn.1 i).2.1
    exact absurd (((mono.le_leftLim hs).trans_lt hr.2).trans_le (mono hst)) (by omega)
  have k := flow_quiet (reads_step (3/4)) hn a h hat q
  rw [flow_init (reads_step (3/4)) hn.1 _ h le_rfl] at k
  exact k.symm

/-- At a slope v ≤ 0 a ring at 1 after the last ring at 0 separates the two scores. -/
lemma one_separated {n : Counts} (hn : good n) {a t : Time} (hat : a ≤ t) {v : ℝ} (hv : v ≤ 0)
    (h1 : n 1 a < n 1 t) (h0 : n 0 t = n 0 a) :
    3/4 ≤ |score (3/4) n full 0 (initialWindow t) .output v -
      score (3/4) n full 1 (initialWindow t) .output v| := by
  set f := run (3/4) n full 0 (fun x => v * x) a
  have r1 := ring_rise hn f h1
  have r0 := run_silent hn hat h0 f
  rw [← run_semi hn (zero_le (a := a)) hat, run_score hn] at r1 r0
  have := le_max_left (f (1-1)) (f 1)
  rw [sub_self] at this
  rw [sub_self] at r1
  push_cast at r1 r0
  rw [abs_sub_comm]
  exact le_trans (by linarith) (le_abs_self _)

/-- The value of the lower bound at distance one. -/
def oneRing : ℝ := 3/4 * ((1 - Real.exp (-1)) * Real.exp (-1))

lemma oneRing_pos : 0 < oneRing :=
  mul_pos (by norm_num) (mul_pos (sub_pos.mpr (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)))
    (Real.exp_pos _))

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {t : Time} {v : ℝ}

lemma spread_one (hA : AnchorLayer.{u}) (hN : Clocks P N) (ht : 1 ≤ t) (v : ℝ) :
    oneRing ≤ Growth.spread P N t v 1 := by
  wlog hv : v ≤ 0 generalizing v
  · rw [← spread_neg hA hN]
    exact this (-v) (by linarith)
  have hat : t - 1 ≤ t := tsub_le_self
  have e := ring_and_quiet hN hat (one_ne_zero (α := ℤ))
  rw [NNReal.coe_sub ht, NNReal.coe_one, sub_sub_cancel] at e
  have i := ((field_int hN t v 0).sub (field_int hN t v 1)).abs
  have k := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => abs_nonneg _) i (3/4)
  refine le_trans ?_ k
  unfold oneRing
  rw [← e]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [search_event hN] with ω hg hω
  have mono : N ω 0 (t-1) ≤ N ω 0 t := (hg.1.1 0).2.1 hat
  exact one_separated hg.1 hat hv hω.1 (by have := hω.2; omega)

/-! ### Prices on a grid -/

/-- The window of prices at a difference D contains a multiple of 1/8 near D. -/
lemma grid_price {D R : ℝ} (hD : |D| ≤ R) {m : ℕ} (hm : 8 * R + 1 ≤ m) :
    ∃ k ∈ Finset.Icc (-(m:ℤ)) m, D < (k:ℝ)/8 ∧ (k:ℝ)/8 < D + 1/4 := by
  have h1 := Int.floor_le (8*D)
  have h2 := Int.lt_floor_add_one (8*D)
  obtain ⟨l, r⟩ := abs_le.mp hD
  refine ⟨⌊8*D⌋ + 1, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · have : (-(m:ℝ)) ≤ ((⌊8*D⌋ + 1 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have : ((⌊8*D⌋ + 1 : ℤ) : ℝ) ≤ (m:ℝ) := by push_cast; linarith
    exact_mod_cast this
  · push_cast; linarith
  · push_cast; linarith

/-- U_n(b) exceeds its value at distance zero by at most J/2. -/
lemma hinge_excess (h5 : BarHinge.{u}) (hN : Clocks P N) (t : Time) (v b : ℝ) (n : ℕ) :
    tiltedHinge P N t v n b - tiltedHinge P N t v 1 b ≤ Growth.spread P N t v n / 2 := by
  obtain ⟨h1, -, hm, -⟩ := h5 Ω P N hN t v
  obtain ⟨hi, -, hJ⟩ := h1 n
  have z : tiltedHinge P N t v 0 b = max (-b) 0 := by simp [tiltedHinge, tiltedDiff]
  have l := hm b (Nat.zero_le 1)
  simp only at l
  have ip : Integrable (fun ω => max (tiltedDiff N t v n ω - b) 0) P :=
    (hi.sub (integrable_const b)).pos_part
  have i0 : Integrable (fun ω => max (tiltedDiff N t v n ω - 0) 0) P :=
    (hi.sub (integrable_const 0)).pos_part
  have q := integral_mono ip (i0.add (integrable_const (max (-b) 0))) fun ω => by
    simp only [Pi.add_apply]
    refine max_le ?_ (by positivity)
    linarith [le_max_left (tiltedDiff N t v n ω - 0) 0, le_max_left (-b) 0]
  simp only [Pi.add_apply] at q
  rw [integral_add i0 (integrable_const _), integral_const, probReal_univ, one_smul] at q
  change tiltedHinge P N t v n b ≤ tiltedHinge P N t v n 0 + _ at q
  linarith

/-- One step in the distance, summed over the prices of the grid. -/
lemma grid_step (h5 : BarHinge.{u}) (hN : Clocks P N) {G : Set Counts} {r : ℝ}
    (hr : 0 ≤ r) (hG : P.real {ω | N ω ∉ G} ≤ 1/8) {j n : ℕ} (hjn : j ≤ n)
    (hgain : ∀ b, r * P.real {ω | N ω ∈ G ∧ meetingWindow v t j b (N ω)} ≤
      tiltedHinge P N t v (j+1) b - tiltedHinge P N t v j b)
    (hmeet : 3/4 ≤ P.real {ω | barAncestor v 0 t (N ω) 0 = barAncestor v 0 t (N ω) j})
    (hJ : 0 < Growth.spread P N t v n) {m : ℕ} (hm : 32 * Growth.spread P N t v n + 1 ≤ m) :
    r * (3/8) ≤ ∑ k ∈ Finset.Icc (-(m:ℤ)) m,
      (tiltedHinge P N t v (j+1) ((k:ℝ)/8) - tiltedHinge P N t v j ((k:ℝ)/8)) := by
  set J := Growth.spread P N t v n
  obtain ⟨h1, -, -, hmono⟩ := h5 Ω P N hN t v
  let D := tiltedDiff N t v j
  have markov : P.real {ω | 4 * J ≤ |D ω|} ≤ 1/4 := by
    have k := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω => abs_nonneg (D ω))
      (h1 j).1.abs (4*J)
    have l : ∫ ω, |D ω| ∂P ≤ J := hmono hjn
    have : 4 * J * P.real {ω | 4 * J ≤ |D ω|} ≤ J := k.trans l
    nlinarith
  let E := fun k : ℤ => {ω | N ω ∈ G ∧ meetingWindow v t j ((k:ℝ)/8) (N ω)}
  have cover : {ω | barAncestor v 0 t (N ω) 0 = barAncestor v 0 t (N ω) j} ⊆
      (⋃ k ∈ Finset.Icc (-(m:ℤ)) m, E k) ∪ ({ω | N ω ∉ G} ∪ {ω | 4 * J ≤ |D ω|}) := by
    intro ω hω
    by_cases hg : N ω ∈ G
    · by_cases hd : 4 * J ≤ |D ω|
      · exact .inr (.inr hd)
      · obtain ⟨k, hk, k1, k2⟩ := grid_price (not_le.mp hd).le (by linarith : 8*(4*J)+1 ≤ (m:ℝ))
        refine .inl (mem_iUnion₂.mpr ⟨k, hk, hg, hω, ?_, ?_⟩)
        · simp only [D, tiltedDiff, field] at k1; linarith
        · simp only [D, tiltedDiff, field] at k2; linarith
    · exact .inr (.inl hg)
  have b1 := (measureReal_mono cover (μ := P)).trans (measureReal_union_le _ _)
  have b2 := measureReal_union_le (μ := P) {ω | N ω ∉ G} {ω | 4 * J ≤ |D ω|}
  have b3 := measureReal_biUnion_finset_le (μ := P) (Finset.Icc (-(m:ℤ)) m) E
  have b4 : 3/8 ≤ ∑ k ∈ Finset.Icc (-(m:ℤ)) m, P.real (E k) := by linarith
  calc r * (3/8) ≤ r * ∑ k ∈ Finset.Icc (-(m:ℤ)) m, P.real (E k) := by gcongr
    _ = ∑ k ∈ Finset.Icc (-(m:ℤ)) m, r * P.real (E k) := Finset.mul_sum ..
    _ ≤ _ := Finset.sum_le_sum fun k _ => hgain _

/-- The sum over all distances below n. -/
lemma grid_sum (h5 : BarHinge.{u}) (hN : Clocks P N) {r : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hstep : ∀ j, 1 ≤ j → j < n → ∀ m : ℕ, 32 * Growth.spread P N t v n + 1 ≤ m →
      r * (3/8) ≤ ∑ k ∈ Finset.Icc (-(m:ℤ)) m,
        (tiltedHinge P N t v (j+1) ((k:ℝ)/8) - tiltedHinge P N t v j ((k:ℝ)/8))) :
    ((n:ℝ) - 1) * (r * (3/8)) ≤
      32 * (Growth.spread P N t v n * (1 + Growth.spread P N t v n)) := by
  set J := Growth.spread P N t v n
  have hJ : 0 ≤ J := integral_nonneg fun ω => abs_nonneg _
  let m := ⌈32 * J + 1⌉₊
  have hm : 32 * J + 1 ≤ m := Nat.le_ceil _
  have hm' : (m:ℝ) < 32 * J + 2 := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 32 * J + 1)
    change (m:ℝ) < _ at this
    linarith
  let K := Finset.Icc (-(m:ℤ)) m
  have low : ((n:ℝ) - 1) * (r * (3/8)) ≤ ∑ j ∈ Finset.Ico 1 n, ∑ k ∈ K,
      (tiltedHinge P N t v (j+1) ((k:ℝ)/8) - tiltedHinge P N t v j ((k:ℝ)/8)) := by
    have q := Finset.card_nsmul_le_sum (Finset.Ico 1 n) (fun j => ∑ k ∈ K,
      (tiltedHinge P N t v (j+1) ((k:ℝ)/8) - tiltedHinge P N t v j ((k:ℝ)/8))) (r * (3/8))
      fun j hj => hstep j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2 m hm
    rwa [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one] at q
  rw [Finset.sum_comm] at low
  have up : ∑ k ∈ K, ∑ j ∈ Finset.Ico 1 n,
      (tiltedHinge P N t v (j+1) ((k:ℝ)/8) - tiltedHinge P N t v j ((k:ℝ)/8)) ≤
        K.card • (J/2) := by
    refine Finset.sum_le_card_nsmul _ _ _ fun k _ => ?_
    rw [Finset.sum_Ico_sub (fun j => tiltedHinge P N t v j ((k:ℝ)/8)) hn]
    exact hinge_excess h5 hN t v _ n
  have card : (K.card : ℝ) = 2 * m + 1 := by
    have : K.card = 2 * m + 1 := by simp only [K, Int.card_Icc]; omega
    rw [this]; push_cast; ring
  rw [nsmul_eq_mul, card] at up
  nlinarith

/-! ### Assembly -/

/-- The first inequality for every slope, with one constant a ≤ 1. -/
lemma spread_lower (hA : AnchorLayer.{u}) (h2 : BarMeeting.{u}) (h5 : BarHinge.{u})
    (h6 : BarRingGain.{u}) : ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t : Time, 2 ≤ t → ∀ (v : ℝ) (n : ℕ), 1 ≤ n →
      (n:ℝ) ≤ a * t / (1 + mad P N t v)^2 →
      a * n / Real.log (2 + (t:ℝ)) ≤ Growth.spread P N t v n * (1 + Growth.spread P N t v n) := by
  obtain ⟨c₁, hc₁, meet⟩ := h2
  obtain ⟨c, C, hc, hC, gain⟩ := h6
  let T : ℝ := 8 * C + 1
  have hT : 1 ≤ T := by simp only [T]; linarith
  let a := min (min c₁ (3*c/512)) (min oneRing (1/(2*T)))
  have ha : 0 < a := lt_min (lt_min hc₁ (by positivity)) (lt_min oneRing_pos (by positivity))
  have a1 : a ≤ c₁ := (min_le_left _ _).trans (min_le_left _ _)
  have a2 : a ≤ 3*c/512 := (min_le_left _ _).trans (min_le_right _ _)
  have a3 : a ≤ oneRing := (min_le_right _ _).trans (min_le_left _ _)
  have a4 : a ≤ 1/(2*T) := (min_le_right _ _).trans (min_le_right _ _)
  have a5 : a * (2*T) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at a4
  refine ⟨a, ha, by nlinarith, fun Ω _ P _ N hN t ht v => ?_⟩
  have ht' : (2:ℝ) ≤ t := by exact_mod_cast ht
  have hl : 1 ≤ Real.log (2 + (t:ℝ)) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  wlog hv : 0 ≤ v generalizing v
  · have k := this (-v) (by linarith)
    simpa only [mad_neg hA hN, spread_neg hA hN] using k
  intro n hn hnt
  set L := mad P N t v
  have hL : 0 ≤ L := integral_nonneg fun ω => abs_nonneg _
  set J := Growth.spread P N t v n
  obtain ⟨-, -, -, hmono⟩ := h5 Ω P N hN t v
  have hJ1 : oneRing ≤ J :=
    (spread_one hA hN (one_le_two.trans ht) v).trans (hmono hn)
  have hJ : 0 < J := oneRing_pos.trans_le hJ1
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [Nat.cast_one, mul_one]
    calc a / Real.log (2 + (t:ℝ)) ≤ a := div_le_self ha.le hl
      _ ≤ J := a3.trans hJ1
      _ ≤ J * (1 + J) := by nlinarith
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn2
  have sq : 1 ≤ (1 + L)^2 := by nlinarith
  have small : (n:ℝ) ≤ a * t := hnt.trans (div_le_self (by positivity) sq)
  have hTt : T ≤ t := by nlinarith
  obtain ⟨G, g⟩ := gain t ht
  obtain ⟨-, hG, g⟩ := g Ω P N hN
  have hG8 : P.real {ω | N ω ∉ G} ≤ 1/8 := by
    refine hG.trans ?_
    rw [div_le_iff₀ (by positivity)]
    simp only [T] at hTt
    nlinarith
  have k := grid_sum (t := t) (v := v) h5 hN (r := c / Real.log (2 + (t:ℝ))) hn
    fun j hj hjn m hm => grid_step h5 hN (by positivity) hG8 hjn.le
      (fun b => (g v hv j hj b).2)
      (meet Ω P N hN t ht v j hj (by
        have h1 : (j:ℝ) ≤ n := by exact_mod_cast hjn.le
        have h2 : a * t / (1+L)^2 ≤ c₁ * t / (1+L)^2 := by gcongr
        exact (h1.trans hnt).trans h2)) hJ hm
  change ((n:ℝ) - 1) * _ ≤ 32 * (J * (1 + J)) at k
  have l0 : 0 < Real.log (2 + (t:ℝ)) := by linarith
  have p : a * n / Real.log (2 + (t:ℝ)) ≤
      (1/32) * (((n:ℝ) - 1) * (c / Real.log (2 + (t:ℝ)) * (3/8))) := by
    rw [show (1/32) * (((n:ℝ) - 1) * (c / Real.log (2 + (t:ℝ)) * (3/8))) =
      (3*c/256 * ((n:ℝ) - 1)) / Real.log (2 + (t:ℝ)) by ring]
    refine div_le_div_of_nonneg_right ?_ l0.le
    have := mul_le_mul_of_nonneg_right a2 (by linarith : (0:ℝ) ≤ n)
    nlinarith [mul_nonneg hc.le (by linarith : (0:ℝ) ≤ n - 2)]
  linarith

/-- **L7.** E:sh-equilibrium-1 from Q0, L2, L5 and L6. -/
theorem spreadLower (hA : AnchorLayer.{u}) (h2 : BarMeeting.{u})
    (h5 : BarHinge.{u}) (h6 : BarRingGain.{u}) : SpreadLower.{u} := by
  obtain ⟨a, ha, ha1, k⟩ := spread_lower hA h2 h5 h6
  refine ⟨a/2, by positivity, fun Ω _ P _ N hN t ht v => ?_⟩
  have ht' : (2:ℝ) ≤ t := by exact_mod_cast ht
  have hl : 1 ≤ Real.log (2 + (t:ℝ)) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  dsimp only
  set l := Real.log (2 + (t:ℝ))
  set L := mad P N t v
  have hL : 0 ≤ L := integral_nonneg fun ω => abs_nonneg _
  have M0 : 0 < (1 + L)^2 := by positivity
  constructor
  · intro n hn hnt
    have hJ : 0 ≤ Growth.spread P N t v n := integral_nonneg fun ω => abs_nonneg _
    refine le_trans ?_ (k Ω P N hN t ht v n hn (hnt.trans ?_))
    · gcongr; linarith
    · gcongr; linarith
  have key : a^2/8 * (t / l) ≤ (1 + L)^4 := by
    have tl : t / l ≤ (t:ℝ) := div_le_self (by linarith) hl
    have tl0 : 0 ≤ (t:ℝ) / l := by positivity
    let n := ⌊a * t / (1+L)^2⌋₊
    by_cases hn : 1 ≤ n
    · have n1 : (n:ℝ) ≤ a * t / (1+L)^2 := Nat.floor_le (by positivity)
      have n2 : a * t / (1+L)^2 < n + 1 := Nat.lt_floor_add_one _
      have n3 : (1:ℝ) ≤ n := by exact_mod_cast hn
      have q := k Ω P N hN t ht v n hn n1
      have J2 : Growth.spread P N t v n ≤ 2 * L := spread_le_mad hA hN t v n
      have J0 : 0 ≤ Growth.spread P N t v n := integral_nonneg fun ω => abs_nonneg _
      have q2 : a * n / l ≤ 4 * (1+L)^2 := q.trans (by nlinarith)
      have n4 : a * t ≤ 2 * n * (1+L)^2 := by
        rw [div_lt_iff₀ M0] at n2
        nlinarith
      rw [div_le_iff₀ (by linarith)] at q2
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left n4 ha.le, mul_le_mul_of_nonneg_right q2 M0.le]
    · have n2 : a * t / (1+L)^2 < 1 := by
        have := Nat.lt_floor_add_one (a * t / (1+L)^2)
        have z : n = 0 := by omega
        change _ < (n:ℝ) + 1 at this
        rwa [z, Nat.cast_zero, zero_add] at this
      rw [div_lt_iff₀ M0, one_mul] at n2
      have : (a*t)^2 ≤ ((1+L)^2)^2 := pow_le_pow_left₀ (by positivity) n2.le 2
      have : a^2/8 * (t/l) ≤ a^2 * (t:ℝ)^2 := by
        have : a^2/8 * (t/l) ≤ a^2/8 * t := by gcongr
        have : a^2 * (t:ℝ) ≤ a^2 * (t:ℝ)^2 := by gcongr; nlinarith
        nlinarith [mul_nonneg (sq_nonneg a) (t.coe_nonneg)]
      nlinarith
  have tl0 : 0 ≤ (t:ℝ) / l := by positivity
  refine le_of_pow_le_pow_left₀ four_ne_zero (by positivity) (le_trans ?_ key)
  rw [mul_pow, ← Real.rpow_natCast (((t:ℝ)/l)^(1/4:ℝ)) 4, ← Real.rpow_mul tl0]
  norm_num
  have a4 : a^4 ≤ a^2 := pow_le_pow_of_le_one ha.le ha1 (by norm_num)
  gcongr
  nlinarith

end TetrominoDeposition.Sh.Upright.Growth
