/-
Le Chen. I5, Chapter 20. Port of SQ1 Q6e, Chapter 20, with moves of reward 3/4. Adapts
Cell/PowerRate{Close,Upper}.
-/
module

public import TetrominoDeposition.Cell.PowerRateClosure
public import TetrominoDeposition.Sh.UprightRate.DisjointBasic
public import TetrominoDeposition.Sh.UprightRate.UpperCalm

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Gain

open Graphical
open Cell (Window initialWindow moveWindow)

universe u

namespace Upper

open Cell Cell.Competition Cell.Extra Function BarTest
open Anchor (pre span_pre)

open Cell.Rate (shortWin tol numbers upper_of_scales)

/-- Apply the square straight estimate with discrepancy n^(3/5). -/
theorem typicalScore (h : UprightGrowth.{u}) : TypicalScore.{u} := by
  obtain ⟨V,hV₀,_⟩ := h.2.1
  have hV : ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → Growth.speed P N = V :=
    fun Ω _ P _ N hn => funext fun a => (hV₀.2.2.2 Ω P N hn).1 a
  obtain ⟨K,c,hK,hc,_,H⟩ := bounds h (V:=V) hV
  have ht := (tendsto_natPow_mul_exp 1 (1/5) c (by norm_num) hc).const_mul (2*K)
  rw [mul_zero] at ht
  obtain ⟨m,hm⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/8 by norm_num)))
  refine ⟨max m 1, ?_⟩
  intro Ω _ P _ N hn n hh
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hh
  have hn0 : (0:ℝ) < n := by linarith
  let b := (n : ℝ) ^ (-(2/5 : ℝ))
  have b0 : 0 < b := Real.rpow_pos_of_pos hn0 _
  have b1 : b ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
  have hR := H Ω P N hn n b hn1 b0 b1 0 n bot_le (by simp) 0 (by norm_num) 0
    (73*n) (by simp)
  rw [tsub_zero,NNReal.coe_natCast] at hR
  have be : b * n = (n:ℝ) ^ ((3:ℝ)/5) := by
    unfold b
    rw [← Real.rpow_add_one hn0.ne',show -(2/5:ℝ)+1 = 3/5 by norm_num]
  have be' : b^2 * n = (n:ℝ) ^ (1/5:ℝ) := by
    unfold b
    rw [← Real.rpow_mul_natCast hn0.le,← Real.rpow_add_one hn0.ne']
    norm_num
  refine le_trans (measure_mono ?_) (le_trans (measure_le_ofReal_real P hR) ?_)
  · intro ω hω
    right
    simp only [mem_ofPred_eq, hV Ω P N hn] at hω
    rw [be,straight,zero_mul,sub_zero]
    exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
  · apply ENNReal.ofReal_le_ofReal
    rw [mul_assoc c,be']
    have ht' := (hm n ((le_max_left _ _).trans hh)).le
    simp only [pow_one] at ht'
    refine le_trans ?_ ht'
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le

theorem upperOfBoost : UpperOfBoost.{u} := by
  intro I hI τ C hτ hτ1 hC ⟨k₀,h⟩
  refine upper_of_scales (θ := 1 - τ/2) (a := 1/4) (C := C) hI.2.2.1 (by linarith) (by linarith)
    (by norm_num) hC (k₀ := k₀) fun k hk hk1 => ?_
  have hkr : (0:ℝ) < k := by exact_mod_cast hk1
  obtain ⟨Ω,_,P,_,N,hc,hp⟩ := h k hk
  have hb : 0 < (k:ℝ)^(-1 + τ/2) / 4 := div_pos (Real.rpow_pos_of_pos hkr _) (by norm_num)
  have e : 1/4 * (k:ℝ)^(-(1 - τ/2)) = (k:ℝ)^(-1 + τ/2) / 4 := by
    rw [show -(1 - τ/2) = -1 + τ/2 by ring]; ring
  obtain ⟨-,hglb,-⟩ := hI.1 Ω P N hc _ hb
  have g : I ((k:ℝ)^(-1 + τ/2) / 4) ≤
      -(Real.log (gainProb P N ((k:ℝ)^(-1 + τ/2) / 4) (k^4)) / ((k^4 : ℕ) : ℝ)) :=
    hglb.1 ⟨k^4,Nat.one_le_pow _ _ hk1,rfl⟩
  have hl : -(C * (k:ℝ)^3) ≤ Real.log (gainProb P N ((k:ℝ)^(-1 + τ/2) / 4) (k^4)) := by
    have := Real.log_le_log (Real.exp_pos _) hp
    rwa [Real.log_exp] at this
  have hk4 : (0:ℝ) < (k:ℝ)^4 := by positivity
  rw [e]
  refine g.trans ?_
  rw [Nat.cast_pow, ← neg_div, div_le_div_iff₀ hk4 hkr]
  calc -Real.log (gainProb P N ((k:ℝ)^(-1 + τ/2) / 4) (k^4)) * k
      ≤ C * (k:ℝ)^3 * k := mul_le_mul_of_nonneg_right (by linarith) hkr.le
    _ = C * (k:ℝ)^4 := by ring

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

/-- When the clocks are rarely not calm and the height at the origin is rarely
below c₀, the field is confined with probability 3/4. -/
lemma conf_likely (h : Clocks P N) {k K D r₀ w₀ : ℕ} {δ : ℝ} (hk : 0 < k)
    (hr₀ : 1 ≤ r₀) (hr₀k : r₀ ≤ k) (hDK : D ≤ K) (hδ : 0 ≤ δ)
    (hw : 2 * (4 * (D : ℝ) + δ * k) ≤ w₀)
    (hcalm : P {ω | ¬ Calm (N ω) k (k ^ 3) K D r₀ (Growth.speed P N 0) δ} ≤
      ENNReal.ofReal (1 / 8))
    {c₀ : ℝ}
    (hlow : P {ω | Sh.run (3/4) (N ω) full 0 (initialLine 0) (horizon k (k ^ 3)) 0 < c₀} ≤
      ENNReal.ofReal (1 / 8)) :
    ENNReal.ofReal (3 / 4) ≤ P {ω | clocksOf N (fun _ => full) ω ∈
        confSet (-(8 * (K : ℤ))) (16 * K + 1) k (k ^ 3) w₀ (initialLine 0) 0 c₀} := by
  have hbox : Finset.Icc (-(8 * (K : ℤ))) (8 * K) ⊆
      Finset.Ico (-(8 * (K : ℤ))) (-(8 * (K : ℤ)) + ((16 * K + 1 : ℕ) : ℤ)) := by
    intro z hz
    rw [Finset.mem_Icc] at hz
    rw [Finset.mem_Ico]
    push_cast
    constructor <;> omega
  have cover : ∀ᵐ ω ∂P, ω ∈ ({ω | clocksOf N (fun _ => full) ω ∈
        confSet (-(8 * (K : ℤ))) (16 * K + 1) k (k ^ 3) w₀ (initialLine 0) 0 c₀} ∪
      {ω | ¬ Calm (N ω) k (k ^ 3) K D r₀ (Growth.speed P N 0) δ} ∪
      {ω | Sh.run (3/4) (N ω) full 0 (initialLine 0) (horizon k (k ^ 3)) 0 < c₀} : Set Ω) := by
    filter_upwards [search_event h] with ω hω
    by_cases hc : Calm (N ω) k (k ^ 3) K D r₀ (Growth.speed P N 0) δ
    · by_cases hs : c₀ ≤ Sh.run (3/4) (N ω) full 0 (initialLine 0) (horizon k (k ^ 3)) 0
      · exact Or.inl (Or.inl (calm_conf _ _ hω.1 hk (pow_pos hk 3) hr₀ hr₀k hDK hδ hbox hw hc hs))
      · exact Or.inr (not_le.mp hs)
    · exact Or.inl (Or.inr hc)
  have one : (1 : ℝ≥0∞) ≤ P {ω | clocksOf N (fun _ => full) ω ∈
        confSet (-(8 * (K : ℤ))) (16 * K + 1) k (k ^ 3) w₀ (initialLine 0) 0 c₀} +
      ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 8) := by
    calc (1 : ℝ≥0∞) = P univ := measure_univ.symm
      _ ≤ P ({ω | clocksOf N (fun _ => full) ω ∈
        confSet (-(8 * (K : ℤ))) (16 * K + 1) k (k ^ 3) w₀ (initialLine 0) 0 c₀} ∪
          {ω | ¬ Calm (N ω) k (k ^ 3) K D r₀ (Growth.speed P N 0) δ} ∪
          {ω | Sh.run (3/4) (N ω) full 0 (initialLine 0) (horizon k (k ^ 3)) 0 < c₀}) :=
          measure_mono_ae (cover.mono fun ω hω _ => hω)
      _ ≤ P ({ω | clocksOf N (fun _ => full) ω ∈
        confSet (-(8 * (K : ℤ))) (16 * K + 1) k (k ^ 3) w₀ (initialLine 0) 0 c₀} ∪
          {ω | ¬ Calm (N ω) k (k ^ 3) K D r₀ (Growth.speed P N 0) δ}) +
          P {ω | Sh.run (3/4) (N ω) full 0 (initialLine 0) (horizon k (k ^ 3)) 0 < c₀} :=
          measure_union_le _ _
      _ ≤ P {ω | clocksOf N (fun _ => full) ω ∈
        confSet (-(8 * (K : ℤ))) (16 * K + 1) k (k ^ 3) w₀ (initialLine 0) 0 c₀} +
          P {ω | ¬ Calm (N ω) k (k ^ 3) K D r₀ (Growth.speed P N 0) δ} +
          P {ω | Sh.run (3/4) (N ω) full 0 (initialLine 0) (horizon k (k ^ 3)) 0 < c₀} := by
          gcongr
          exact measure_union_le _ _
      _ ≤ _ := by gcongr
  have e : ENNReal.ofReal (3 / 4) + (ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 8)) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  rw [← e, add_assoc] at one
  exact (ENNReal.add_le_add_iff_right (by simp)).mp one

/-- The gain k^(−1+τ/2)/4 over the time k⁴ has probability at least
exp(−16 k³), when the clocks are rarely not calm and the score is typical. -/
theorem gain_low (h : Clocks P N) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {k : ℕ}
    (hx : 2808 ≤ (k : ℝ) ^ (1 - τ))
    (hcalm : P {ω | ¬ Calm (N ω) k (k ^ 3) (73 * k ^ 4) (73 * shortWin τ k) (shortWin τ k)
      (Growth.speed P N 0) (tol τ k)} ≤ ENNReal.ofReal (1 / 8))
    (hlow : P {ω | Sh.run (3/4) (N ω) full 0 (initialLine 0) ((k ^ 3 * k : ℕ) : Time) 0 <
      Growth.speed P N 0 * ((k ^ 3 * k : ℕ) : ℝ) -
        ((k ^ 3 * k : ℕ) : ℝ) ^ ((3 : ℝ) / 5)} ≤ ENNReal.ofReal (1 / 8)) :
    Real.exp (-(16 * (k : ℝ) ^ 3)) ≤ gainProb P N ((k : ℝ) ^ (-1 + τ / 2) / 4) (k ^ 4) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := numbers hτ0 hτ1 hx
  have hk0 : (0 : ℝ) < k := by linarith
  have hkpos : 0 < k := by exact_mod_cast hk0
  have hDK : 73 * shortWin τ k ≤ 73 * k ^ 4 :=
    Nat.mul_le_mul_left 73 (n3.trans (Nat.le_self_pow (by norm_num) k))
  have hδ : 0 ≤ tol τ k := by unfold tol; positivity
  have hw1 : 1 ≤ ⌈(k : ℝ) ^ (1 - τ)⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have pc := conf_likely h hkpos n2 n3 hDK hδ n4 hcalm hlow
  obtain ⟨lam, hlam⟩ : ∃ lam : Time, (lam : ℝ) = (k : ℝ) ^ (-1 + τ / 2) :=
    ⟨Real.toNNReal _, Real.coe_toNNReal _ (by positivity)⟩
  have hT : ((horizon k (k ^ 3) : Time) : ℝ) = ((k ^ 3 * k : ℕ) : ℝ) := by simp [horizon]
  have tb := tube_boost (-(8 * ((73 * k ^ 4 : ℕ) : ℤ))) (16 * (73 * k ^ 4) + 1)
    (AnchorTest.marked h) (AnchorTest.marked h) lam hkpos
    (pow_pos hkpos 3) hw1 (initialLine 0) 0
    (Growth.speed P N 0 * ((k ^ 3 * k : ℕ) : ℝ) - ((k ^ 3 * k : ℕ) : ℝ) ^ ((3 : ℝ) / 5))
  have sf := score_le_flow (-(8 * ((73 * k ^ 4 : ℕ) : ℤ))) (16 * (73 * k ^ 4) + 1) h
    (horizon k (k ^ 3)) (initialLine 0) 0
    (Growth.speed P N 0 * ((k ^ 3 * k : ℕ) : ℝ) - ((k ^ 3 * k : ℕ) : ℝ) ^ ((3 : ℝ) / 5) +
      lam * horizon k (k ^ 3) / 2)
  rw [show k ^ 4 = k ^ 3 * k from pow_succ k 3]
  have gp0 : 0 ≤ gainProb P N ((k : ℝ) ^ (-1 + τ / 2) / 4) (k ^ 3 * k) := measureReal_nonneg
  have incl : P {ω | Growth.speed P N 0 * ((k ^ 3 * k : ℕ) : ℝ) -
        ((k ^ 3 * k : ℕ) : ℝ) ^ ((3 : ℝ) / 5) + lam * horizon k (k ^ 3) / 2 ≤
        Sh.run (3/4) (N ω) full 0 (initialLine 0) (horizon k (k ^ 3)) 0} ≤
      ENNReal.ofReal (gainProb P N ((k : ℝ) ^ (-1 + τ / 2) / 4) (k ^ 3 * k)) := by
    rw [gainProb, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    apply measure_mono_ae
    filter_upwards [(depth_and_good h).2] with ω hn hω
    have hω' : Growth.speed P N 0 * ((k ^ 3 * k : ℕ) : ℝ) -
        ((k ^ 3 * k : ℕ) : ℝ) ^ ((3 : ℝ) / 5) + lam * horizon k (k ^ 3) / 2 ≤
        Sh.run (3/4) (N ω) full 0 (initialLine 0) (horizon k (k ^ 3)) 0 := hω
    rw [hT, hlam] at hω'
    show (Growth.speed P N 0 + (k : ℝ) ^ (-1 + τ / 2) / 4) * ((k ^ 3 * k : ℕ) : ℝ) ≤
      free (N ω) ((k ^ 3 * k : ℕ) : Time) 0
    rw [run_free hn] at hω'
    linarith only [hω', n5]
  have e2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp 1
    linarith
  have half : ENNReal.ofReal (1 / 2) ≤
      1 - ENNReal.ofReal (Real.exp (-((lam : ℝ) * horizon k (k ^ 3) / 8))) := by
    have he : Real.exp (-((lam : ℝ) * horizon k (k ^ 3) / 8)) ≤ 1 / 2 := by
      rw [hT, hlam]
      calc Real.exp (-((k : ℝ) ^ (-1 + τ / 2) * ((k ^ 3 * k : ℕ) : ℝ) / 8))
          ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith only [n6])
        _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
        _ ≤ 1 / 2 := by
            rw [one_div]
            exact inv_anti₀ (by norm_num) e2
    calc ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 - 1 / 2) := by norm_num
      _ = ENNReal.ofReal 1 - ENNReal.ofReal (1 / 2) := ENNReal.ofReal_sub _ (by norm_num)
      _ = 1 - ENNReal.ofReal (1 / 2) := by rw [ENNReal.ofReal_one]
      _ ≤ _ := tsub_le_tsub_left (ENNReal.ofReal_le_ofReal he) 1
  have hE : (lam : ℝ) ^ 2 * (((k ^ 3 : ℕ) : ℝ) *
      ((2 * ((2 * ⌈(k : ℝ) ^ (1 - τ)⌉₊ : ℕ) : ℝ) + 1) * k)) ≤ 5 * (k : ℝ) ^ 3 := by
    rw [hlam]
    exact n7
  have step1 : (ENNReal.ofReal (3 / 4) * ENNReal.ofReal (1 / 2)) ^ 2 ≤
      (9 ^ k ^ 3) ^ 2 * (ENNReal.ofReal (gainProb P N ((k : ℝ) ^ (-1 + τ / 2) / 4) (k ^ 3 * k)) *
        ENNReal.ofReal (Real.exp ((lam : ℝ) ^ 2 * (((k ^ 3 : ℕ) : ℝ) *
          ((2 * ((2 * ⌈(k : ℝ) ^ (1 - τ)⌉₊ : ℕ) : ℝ) + 1) * k))))) := by
    refine (le_trans ?_ tb).trans ?_
    · gcongr
    · gcongr
      exact sf.trans incl
  have hreal : ((3 : ℝ) / 4 * (1 / 2)) ^ 2 ≤
      ((9 : ℝ) ^ k ^ 3) ^ 2 * (gainProb P N ((k : ℝ) ^ (-1 + τ / 2) / 4) (k ^ 3 * k) *
        Real.exp ((lam : ℝ) ^ 2 * (((k ^ 3 : ℕ) : ℝ) *
          ((2 * ((2 * ⌈(k : ℝ) ^ (1 - τ)⌉₊ : ℕ) : ℝ) + 1) * k)))) := by
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul gp0,
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by norm_num)]
    simpa using step1
  have k3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ (by linarith)
  have h9 : ((9 : ℝ) ^ k ^ 3) ^ 2 ≤ Real.exp (8 * (k : ℝ) ^ 3) := by
    have e4 : Real.exp 4 = Real.exp 1 ^ 4 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    have n9 : (9 : ℝ) ≤ Real.exp 4 := by
      rw [e4]
      calc (9 : ℝ) ≤ 2 ^ 4 := by norm_num
        _ ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) e2 4
    calc ((9 : ℝ) ^ k ^ 3) ^ 2 ≤ (Real.exp 4 ^ k ^ 3) ^ 2 := by gcongr
      _ = Real.exp (8 * (k : ℝ) ^ 3) := by
          rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
          congr 1
          push_cast
          ring
  have h3 : Real.exp (-3) ≤ ((3 : ℝ) / 4 * (1 / 2)) ^ 2 := by
    have e3 : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    have n8 : (8 : ℝ) ≤ Real.exp 3 := by
      rw [e3]
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) e2 3
    calc Real.exp (-3) = (Real.exp 3)⁻¹ := Real.exp_neg 3
      _ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) n8
      _ ≤ ((3 : ℝ) / 4 * (1 / 2)) ^ 2 := by norm_num
  have chain : Real.exp (-3) ≤ gainProb P N ((k : ℝ) ^ (-1 + τ / 2) / 4) (k ^ 3 * k) *
      Real.exp (13 * (k : ℝ) ^ 3) := by
    calc Real.exp (-3) ≤ ((3 : ℝ) / 4 * (1 / 2)) ^ 2 := h3
      _ ≤ _ := hreal
      _ ≤ Real.exp (8 * (k : ℝ) ^ 3) *
          (gainProb P N ((k : ℝ) ^ (-1 + τ / 2) / 4) (k ^ 3 * k) *
            Real.exp (5 * (k : ℝ) ^ 3)) := by
          gcongr
      _ = gainProb P N ((k : ℝ) ^ (-1 + τ / 2) / 4) (k ^ 3 * k) *
          Real.exp (13 * (k : ℝ) ^ 3) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          ring
  refine le_of_mul_le_mul_right ?_ (Real.exp_pos (13 * (k : ℝ) ^ 3))
  refine le_trans ?_ chain
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [k3])

/-- The upper bound for square anchors from its three parts. -/
theorem rateUpper_of_parts (h1 : TypicalScore.{u}) (h3 : CalmLikely.{u})
    (h2 : UpperOfBoost.{u}) (I : ℝ → ℝ) (hI : RateFacts.{u} I) : RateUpper I := by
  obtain ⟨n₀, hn₀⟩ := h1
  obtain ⟨τ, hτ0, hτ1, k₀, hk₀⟩ := h3
  obtain ⟨S, mS, Q, hQ, M, A, g⟩ := bits_exist.{u} 1
  refine h2 I hI τ 16 hτ0 hτ1 (by norm_num)
    ⟨max (max k₀ n₀) ⌈(2808 : ℝ) ^ (1 / (1 - τ))⌉₊, fun k hk => ⟨S, mS, Q, hQ, M, g.1, ?_⟩⟩
  have hkk : k₀ ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
  have hkn : n₀ ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
  have hx : 2808 ≤ (k : ℝ) ^ (1 - τ) := by
    have hc : (2808 : ℝ) ^ (1 / (1 - τ)) ≤ k :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hk)
    calc (2808 : ℝ) = ((2808 : ℝ) ^ (1 / (1 - τ))) ^ (1 - τ) := by
          rw [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ (by linarith),
            Real.rpow_one]
      _ ≤ (k : ℝ) ^ (1 - τ) := Real.rpow_le_rpow (by positivity) hc (by linarith)
  have hkk3 : k ≤ k ^ 3 * k := by
    rcases Nat.eq_zero_or_pos k with h0 | hp
    · simp [h0]
    · exact Nat.le_mul_of_pos_left k (pow_pos hp 3)
  exact gain_low g.1 hτ0 hτ1 hx (hk₀ S Q M g.1 k hkk) (hn₀ S Q M g.1 (k ^ 3 * k) (hkn.trans hkk3))

end Upper

/-- The upper power, Chapter 20, from I1 and the segment bound. -/
theorem rateUpper (h : UprightGrowth.{u}) (hs : BarSegment.{u}) {I : ℝ → ℝ}
    (hI : RateFacts.{u} I) : Cell.RateUpper I :=
  Upper.rateUpper_of_parts (Upper.typicalScore h) (Upper.calmLikely hs) Upper.upperOfBoost I hI

end TetrominoDeposition.Sh.Upright.Gain
