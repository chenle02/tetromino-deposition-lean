/-
Le Chen. T:power-velocity from the gap estimate at positive fractions and the common band. The
covering is done at each fraction, zero included. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Mix.PowerVelocity.Covering
public import TetrominoDeposition.Mix.PowerVelocity.Passage
import TetrominoDeposition.Mix.Frac.Speed
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped NNReal Topology

namespace TetrominoDeposition.Mix.PowerVelocity

universe u

/-- A smaller band is a strict band. -/
lemma band_mono {g : ℝ → ℝ} {R R' : ℝ} (hR : R ≤ R') (h : StrictBand g R') : StrictBand g R := by
  have sub : Icc (-(4 * R)) (4 * R) ⊆ Icc (-(4 * R')) (4 * R') :=
    Icc_subset_Icc (by linarith) (by linarith)
  exact ⟨fun v hv => h.1 v (sub hv), h.2.1.mono sub, h.2.2.mono sub⟩

/-- The gap grows with the step. -/
lemma gap_mono {g : ℝ → ℝ} {R v r h : ℝ} (hg : StrictBand g R) (hv : v ∈ Icc (-R) R) (hr : 0 < r)
    (hrh : r ≤ h) (hh : h ≤ R) :
    (g (v + r) + g (v - r)) / 2 - g v ≤ (g (v + h) + g (v - h)) / 2 - g v := by
  rcases hrh.eq_or_lt with rfl | hlt
  · exact le_rfl
  have h1 := (band_chord hg (x := v + r) (y := v + h) (by linarith [hv.1]) (by linarith)
    (by linarith [hv.2])).1
  have h2 := (band_chord hg (x := v - h) (y := v - r) (by linarith [hv.1]) (by linarith)
    (by linarith [hv.2])).2
  have m : deriv g (v - r) ≤ deriv g (v + r) := hg.2.2.monotoneOn
    ⟨by linarith [hv.1], by linarith [hv.2]⟩ ⟨by linarith [hv.1], by linarith [hv.2]⟩ (by linarith)
  have k : deriv g (v - r) * (v - r - (v - h)) ≤ deriv g (v + r) * (v + h - (v + r)) := by
    rw [show v - r - (v - h) = h - r by ring, show v + h - (v + r) = h - r by ring]
    exact mul_le_mul_of_nonneg_right m (by linarith)
  linarith

lemma one_le_log_two_add {A : ℝ} (hA : 2 ≤ A) : 1 ≤ Real.log (2 + A) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

/-- Sixteen logarithms cost a small power. -/
lemma log_sixteen {A θ : ℝ} (hA : 2 ≤ A) (hθ : 0 < θ) :
    Real.log (2 + A) ^ 16 ≤ (32 / θ) ^ 16 * A ^ θ := by
  have A0 : 0 < A := by linarith
  have a1 : Real.log (2 + A) ≤ 2 * Real.log A := by
    rw [← Real.log_rpow A0]
    exact Real.log_le_log (by linarith) (by rw [Real.rpow_two]; nlinarith)
  have a2 : Real.log A ≤ A ^ (θ / 16) / (θ / 16) := Real.log_le_rpow_div A0.le (by positivity)
  calc Real.log (2 + A) ^ 16 ≤ (32 / θ * A ^ (θ / 16)) ^ 16 := by
        refine pow_le_pow_left₀ (zero_le_one.trans (one_le_log_two_add hA)) ?_ 16
        calc _ ≤ 2 * (A ^ (θ / 16) / (θ / 16)) := by linarith
          _ = _ := by field_simp; norm_num
    _ = _ := by
        rw [mul_pow, ← Real.rpow_natCast (A ^ (θ / 16)), ← Real.rpow_mul A0.le]
        congr 2; push_cast; ring

/-- The count of the covering, in powers of A and M. -/
lemma cover_arith {R c C θ A M : ℝ} (hR : 0 < R) (hc : 0 < c) (hC : 0 < C) (hθ : 0 < θ)
    (hA : 2 ≤ A) (hM : 1 ≤ M) :
    20 * R * (2 * M * C * A ^ θ / A) / (c / (2 * M * C * A ^ θ * Real.log (2 + A) ^ 8)) ^ 2 ≤
      160 * R * C ^ 3 / c ^ 2 * (32 / θ) ^ 16 * A ^ (-1 + 4 * θ) * M ^ 3 := by
  have A0 : 0 < A := by linarith
  have L0 : 0 < Real.log (2 + A) := zero_lt_one.trans_le (one_le_log_two_add hA)
  have k := log_sixteen hA hθ
  have e : A ^ (-1 + 4 * θ) = (A ^ θ) ^ 4 / A := by
    rw [Real.rpow_add A0, Real.rpow_neg_one, ← Real.rpow_natCast (A ^ θ), ← Real.rpow_mul A0.le]
    push_cast
    rw [mul_comm θ 4]; ring
  have a0 : 0 < A ^ θ := Real.rpow_pos_of_pos A0 _
  rw [e]
  set a := A ^ θ
  set L := Real.log (2 + A)
  calc _ = 160 * R * C ^ 3 / c ^ 2 * M ^ 3 * a ^ 3 / A * L ^ 16 := by field_simp; ring
    _ ≤ 160 * R * C ^ 3 / c ^ 2 * M ^ 3 * a ^ 3 / A * ((32 / θ) ^ 16 * a) :=
        mul_le_mul_of_nonneg_left k (by positivity)
    _ = _ := by ring

/-- E:power-velocity at one fraction, from the gap estimate there. -/
lemma first_bound {α : unitInterval} {R θ c C : ℝ} {g : ℝ → ℝ} {D V : ℝ≥0 → ℝ → ℝ}
    {μ : Measure ℝ} (hR : 0 < R) (hθ : 0 < θ) (hc : 0 < c) (hC : 0 < C) (hcC : c ≤ R * C)
    (gap : AgeGapAt.{u} α R θ c C) (hg : ScoreSpeed.{u} α g) (hs : ScoreSpread.{u} α D V)
    (hD : ∀ s v, 0 ≤ D s v) (hb : StrictBand g R) (hμ : VelocityMeasure g R μ) {A M : ℝ}
    (hA : 2 ≤ A) (hM : 1 ≤ M) :
    μ {v | v ∈ Icc (-R) R ∧ sInf ((fun s : ℝ≥0 => 1 + D s v) '' {s | A ≤ s}) ≤ M} ≤
      ENNReal.ofReal (160 * R * C ^ 3 / c ^ 2 * (32 / θ) ^ 16 * A ^ (-1 + 4 * θ) * M ^ 3) := by
  have A0 : 0 < A := by linarith
  have L1 := one_le_log_two_add hA
  have L8 : 1 ≤ Real.log (2 + A) ^ 8 := one_le_pow₀ L1
  have a1 : 1 ≤ A ^ θ := Real.one_le_rpow (by linarith) hθ.le
  set L := Real.log (2 + A) ^ 8 with hL
  set bs := 2 * M * C * A ^ θ with hbs
  have small {b : ℝ} (h : C ≤ b) : 0 < c / (b * L) ∧ c / (b * L) ≤ R := by
    have b0 : 0 < b := hC.trans_le h
    refine ⟨by positivity, (div_le_iff₀ (by positivity)).2 (hcC.trans ?_)⟩
    refine mul_le_mul_of_nonneg_left (h.trans ?_) hR.le
    exact le_mul_of_one_le_right b0.le L8
  have Cb : C ≤ bs := by
    have : 1 ≤ 2 * M * A ^ θ := by nlinarith
    calc C ≤ C * (2 * M * A ^ θ) := le_mul_of_one_le_right hC.le this
      _ = bs := by rw [hbs]; ring
  have bs0 : 0 < bs := hC.trans_le Cb
  refine (coveringBound g R μ hR hb hμ _ (sep_subset _ _) (c / (bs * L)) (bs / A) (small Cb).1
    (small Cb).2 (by positivity) fun v hv => ?_).trans
    (ENNReal.ofReal_le_ofReal (cover_arith hR hc hC hθ hA hM))
  obtain ⟨hvR, hinf⟩ := hv
  have ne : ((fun s : ℝ≥0 => 1 + D s v) '' {s | A ≤ s}).Nonempty :=
    ⟨_, ⟨A.toNNReal, Real.le_coe_toNNReal A, rfl⟩⟩
  obtain ⟨_, ⟨t, ht, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt ne
    (hinf.trans_lt (by linarith : M < 2 * M))
  beta_reduce at hlt
  have k := gap g D V hg hs v (abs_le.2 hvR) A t hA ht
  dsimp only at k
  rw [← hL] at k
  set b := C * A ^ θ * (1 + D t v) with hbd
  have b1 : C ≤ b := by
    have : 1 ≤ A ^ θ * (1 + D t v) := one_le_mul_of_one_le_of_one_le a1 (by linarith [hD t v])
    calc C ≤ C * (A ^ θ * (1 + D t v)) := le_mul_of_one_le_right hC.le this
      _ = b := by rw [hbd]; ring
  have b2 : b ≤ bs := by
    calc b ≤ C * A ^ θ * (2 * M) := mul_le_mul_of_nonneg_left hlt.le (by positivity)
      _ = bs := by rw [hbs]; ring
  have b0 : 0 < b := hC.trans_le b1
  refine (gap_mono hb hvR (small Cb).1 ?_ (small b1).2).trans ?_
  · exact div_le_div_of_nonneg_left hc.le (by positivity)
      (mul_le_mul_of_nonneg_right b2 (by positivity))
  · rw [le_div_iff₀ A0, mul_comm]
    exact k.trans b2

/-- The slopes at which the variance is small at some age from A on. -/
def slowSlopes (V : ℝ≥0 → ℝ → ℝ) (R η A : ℝ) : Set ℝ :=
  {v | v ∈ Icc (-R) R ∧ ∃ s : ℝ≥0, A ≤ s ∧ V s v ≤ A ^ (2 / 3 - η)}

/-- The mass of the slow slopes, from the first display with ζ = η/2 and M = 1 + A^(1/3-η/2). -/
lemma slowSlopes_mass {R K η : ℝ} {D V : ℝ≥0 → ℝ → ℝ} {μ : Measure ℝ} (hK : 0 < K) (hη' : η < 2 / 3)
    (hDV : ∀ s v, 0 ≤ D s v ∧ D s v ^ 2 ≤ V s v) {A : ℝ} (hA : 2 ≤ A)
    (h : ∀ M : ℝ, 1 ≤ M →
      μ {v | v ∈ Icc (-R) R ∧ sInf ((fun s : ℝ≥0 => 1 + D s v) '' {s | A ≤ s}) ≤ M} ≤
        ENNReal.ofReal (K * A ^ (-1 + η / 2) * M ^ 3)) :
    μ (slowSlopes V R η A) ≤ ENNReal.ofReal (8 * K * A ^ (-η)) := by
  have A0 : 0 < A := by linarith
  set a := A ^ (1 / 3 - η / 2) with ha
  have a1 : 1 ≤ a := Real.one_le_rpow (by linarith) (by linarith)
  have a2 : A ^ (2 / 3 - η) = a ^ 2 := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul A0.le]; congr 1; push_cast; ring
  have sub : slowSlopes V R η A ⊆
      {v | v ∈ Icc (-R) R ∧ sInf ((fun s : ℝ≥0 => 1 + D s v) '' {s | A ≤ s}) ≤ 1 + a} := by
    intro v hv
    obtain ⟨hvR, s, hs, hV⟩ := hv
    have hm : 1 + D s v ∈ (fun s : ℝ≥0 => 1 + D s v) '' {s | A ≤ s} := ⟨s, hs, rfl⟩
    refine ⟨hvR, (csInf_le ⟨0, ?_⟩ hm).trans ?_⟩
    · rintro _ ⟨t, -, rfl⟩
      have := (hDV t v).1
      change 0 ≤ 1 + D t v
      linarith
    · have := ((hDV s v).2.trans hV).trans_eq a2
      have := (pow_le_pow_iff_left₀ (hDV s v).1 (by linarith) two_ne_zero).1 this
      change 1 + D s v ≤ 1 + a
      linarith
  refine (measure_mono sub).trans ((h (1 + a) (by linarith)).trans
    (ENNReal.ofReal_le_ofReal ?_))
  have p : (1 + a) ^ 3 ≤ (2 * a) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
  have e : A ^ (-1 + η / 2) * a ^ 3 = A ^ (-η) := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul A0.le, ← Real.rpow_add A0]
    congr 1; push_cast; ring
  calc K * A ^ (-1 + η / 2) * (1 + a) ^ 3 ≤ K * A ^ (-1 + η / 2) * (2 * a) ^ 3 :=
        mul_le_mul_of_nonneg_left p (by positivity)
    _ = 8 * K * (A ^ (-1 + η / 2) * a ^ 3) := by ring
    _ = _ := by rw [e]

/-- The lower exponent from the dyadic ages. -/
lemma liminf_lower {W : ℝ≥0 → ℝ} (up : ∃ K : ℝ, ∀ s : ℝ≥0, 1 ≤ s → W s ≤ K * s)
    (low : ∀ k : ℕ, ∃ J : ℕ, ∀ j ≥ J, ∀ s : ℝ≥0, (2 : ℝ) ^ (j + 1) ≤ s →
      ((2 : ℝ) ^ (j + 1)) ^ (2 / 3 - 1 / ((k : ℝ) + 2)) < W s) :
    2 / 3 ≤ liminf (fun s : ℝ≥0 => Real.log (W s) / Real.log s) atTop := by
  have lin : Tendsto (fun s : ℝ≥0 => Real.log s) atTop atTop :=
    Real.tendsto_log_atTop.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)
  -- from the age 2^(J+1) on, the exponent 2/3 - 1/(k+2) holds with a loss of one factor 2
  have main (k : ℕ) : ∀ᶠ s : ℝ≥0 in atTop, 0 < W s ∧
      (2 / 3 - 1 / ((k : ℝ) + 2)) * (Real.log s - Real.log 2) ≤ Real.log (W s) := by
    obtain ⟨J, hJ⟩ := low k
    have ex : 0 ≤ 2 / 3 - 1 / ((k : ℝ) + 2) := by
      have : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by simp)
      linarith
    filter_upwards [eventually_ge_atTop ((2 : ℝ≥0) ^ (J + 1))] with s hs
    have hs' : (2 : ℝ) ^ (J + 1) ≤ s := by exact_mod_cast hs
    obtain ⟨n, n1, n2⟩ := exists_nat_pow_near ((one_le_pow₀ one_le_two).trans hs')
      (one_lt_two : (1 : ℝ) < 2)
    have hn : J + 1 < n + 1 := (pow_lt_pow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).1
      (hs'.trans_lt n2)
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    have w := hJ j (by omega) s n1
    have p : (0 : ℝ) < 2 ^ (j + 1) := by positivity
    have s0 : (0 : ℝ) < s := p.trans_le n1
    refine ⟨(Real.rpow_pos_of_pos p _).trans w, ?_⟩
    have l1 := Real.log_le_log (Real.rpow_pos_of_pos p _) w.le
    rw [Real.log_rpow p] at l1
    refine (mul_le_mul_of_nonneg_left ?_ ex).trans l1
    have l2 := Real.log_le_log s0 n2.le
    rw [pow_succ, Real.log_mul p.ne' two_ne_zero] at l2
    linarith
  have cob : IsCoboundedUnder (· ≥ ·) atTop
      (fun s : ℝ≥0 => Real.log (W s) / Real.log s) := by
    obtain ⟨K, hK⟩ := up
    refine IsBoundedUnder.isCoboundedUnder_ge
      (isBoundedUnder_of_eventually_le (a := |Real.log (max K 1)| + 1) ?_)
    filter_upwards [main 0, eventually_ge_atTop 1, lin.eventually_ge_atTop 1] with s h1 h2 h3
    have s0 : (0 : ℝ) < s := zero_lt_one.trans_le (by exact_mod_cast h2)
    have m0 : 0 < max K 1 := lt_max_of_lt_right one_pos
    have l := Real.log_le_log h1.1 ((hK s h2).trans
      (mul_le_mul_of_nonneg_right (le_max_left K 1) s0.le))
    rw [Real.log_mul m0.ne' s0.ne'] at l
    rw [div_le_iff₀ (by linarith)]
    nlinarith [le_abs_self (Real.log (max K 1)), abs_nonneg (Real.log (max K 1))]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  have hk' : 1 / ((k : ℝ) + 2) < ε / 2 :=
    (one_div_le_one_div_of_le (by positivity) (by linarith)).trans_lt hk
  have k0 : 0 < 1 / ((k : ℝ) + 2) := by positivity
  suffices h : 2 / 3 - ε ≤ liminf (fun s : ℝ≥0 => Real.log (W s) / Real.log s) atTop by linarith
  refine le_liminf_of_le cob ?_
  filter_upwards [main k, lin.eventually_ge_atTop (max 1 (2 * Real.log 2 / ε))] with s h1 h2
  have l0 : 0 < Real.log s := zero_lt_one.trans_le ((le_max_left _ _).trans h2)
  have l1 := (le_max_right _ _).trans h2
  rw [div_le_iff₀ hε] at l1
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [le_div_iff₀ l0]
  refine le_trans ?_ h1.2
  nlinarith [mul_le_mul_of_nonneg_right hk'.le l0.le, mul_pos k0 l2]

/-- E:power-velocity-liminf at one fraction, by Borel-Cantelli along the dyadic ages. -/
lemma almost_every {R : ℝ} {V : ℝ≥0 → ℝ → ℝ} {μ : Measure ℝ} (hμ : μ (Icc (-R) R)ᶜ = 0)
    (up : ∀ v : ℝ, |v| ≤ R → ∃ K : ℝ, ∀ s : ℝ≥0, 1 ≤ s → V s v ≤ K * s)
    (h : ∀ η : ℝ, 0 < η → η < 2 / 3 → ∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, 2 ≤ A →
      μ (slowSlopes V R η A) ≤ ENNReal.ofReal (C * A ^ (-η))) :
    ∀ᵐ v ∂μ, 2 / 3 ≤ liminf (fun s : ℝ≥0 => Real.log (V s v) / Real.log s) atTop := by
  have bc (k : ℕ) : ∀ᵐ v ∂μ, ∀ᶠ j : ℕ in atTop,
      v ∉ slowSlopes V R (1 / ((k : ℝ) + 2)) ((2 : ℝ) ^ (j + 1)) := by
    have k0 : 0 < 1 / ((k : ℝ) + 2) := by positivity
    have k1 : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by simp)
    obtain ⟨C, hC, hm⟩ := h _ k0 (by linarith)
    set η := 1 / ((k : ℝ) + 2)
    set q : ℝ := 2 ^ (-η) with hq
    have q0 : 0 < q := Real.rpow_pos_of_pos two_pos _
    have q1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have sum : Summable fun j : ℕ => C * q ^ (j + 1) :=
      ((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one q0.le q1)).mul_left C
    refine ae_eventually_notMem (ne_top_of_le_ne_top sum.tsum_ofReal_ne_top
      (tsum_le_tsum fun j => ?_))
    refine (hm _ ?_).trans_eq ?_
    · rw [pow_succ]
      linarith [one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) (n := j)]
    · rw [hq, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
        ← Real.rpow_mul two_pos.le, mul_comm (-η)]
  have band : ∀ᵐ v ∂μ, v ∈ Icc (-R) R := hμ
  filter_upwards [ae_all_iff.2 bc, band] with v hv hvR
  refine liminf_lower (up v (abs_le.2 hvR)) fun k => ?_
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hv k)
  exact ⟨J, fun j hj s hs => not_le.1 fun hle => hJ j hj ⟨hvR, s, hs, hle⟩⟩

/-- **T:power-velocity from its two inputs.** -/
theorem powerVelocity_of (h₁ : PositiveGap.{u}) (h₃ : CommonBand.{u}) :
    PowerVelocityTarget.{u} := by
  obtain ⟨R₁, hR₁, gap⟩ := h₁
  obtain ⟨R₃, hR₃, band⟩ := h₃
  obtain ⟨ex, U, hU, sup⟩ := spreadSupply.{u}
  obtain ⟨g, hg, -⟩ := Frac.fractionLimits.{u}.2
  choose D V hs using ex
  set R := min R₁ (min R₃ U) with hRd
  have hR : 0 < R := lt_min hR₁ (lt_min hR₃ hU)
  have r₃ : R ≤ R₃ := (min_le_right _ _).trans (min_le_left _ _)
  have rU : R ≤ U := (min_le_right _ _).trans (min_le_right _ _)
  have hb (α : unitInterval) : StrictBand (g α) R := band_mono r₃ (band α _ (hg α))
  choose μ hμ using fun α => measureExists (g α) R hR (hb α)
  have hDV (α : unitInterval) := (sup α (D α) (V α) (hs α)).1
  have first (ζ : ℝ) (hζ : 0 < ζ) : ∃ C : ℝ, 0 < C ∧ ∀ (α : unitInterval) (A M : ℝ), 2 ≤ A →
      1 ≤ M → μ α {v | v ∈ Icc (-R) R ∧ sInf ((fun s : ℝ≥0 => 1 + D α s v) '' {s | A ≤ s}) ≤ M} ≤
        ENNReal.ofReal (C * A ^ (-1 + ζ) * M ^ 3) := by
    set θ := min (ζ / 4) (1 / 8) with hθd
    have hθ : 0 < θ := lt_min (by positivity) (by norm_num)
    have hθ₁ : θ < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
    have hθ₂ : 4 * θ ≤ ζ := by linarith [min_le_left (ζ / 4) (1 / 8)]
    obtain ⟨c, C, hc, hC, hcC, pos⟩ := gap R ⟨hR, min_le_left _ _⟩ θ ⟨hθ, hθ₁⟩
    have all (α : unitInterval) : AgeGapAt.{u} α R θ c C := by
      rcases (α.2.1 : (0 : ℝ) ≤ α).eq_or_lt with ha | ha
      · obtain rfl : α = 0 := Subtype.ext ha.symm
        exact ageGapPassage R θ c C hc hC pos
      · exact pos α ha
    refine ⟨160 * R * C ^ 3 / c ^ 2 * (32 / θ) ^ 16, by positivity, fun α A M hA hM => ?_⟩
    refine (first_bound hR hθ hc hC hcC (all α) (hg α) (hs α) (fun s v => (hDV α s v).1) (hb α)
      (hμ α) hA hM).trans (ENNReal.ofReal_le_ofReal ?_)
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ A)
      (by linarith : -1 + 4 * θ ≤ -1 + ζ)
    gcongr
  have mass (η : ℝ) (h0 : 0 < η) (h1 : η < 2 / 3) : ∃ C : ℝ, 0 < C ∧ ∀ (α : unitInterval)
      (A : ℝ), 2 ≤ A → μ α (slowSlopes (V α) R η A) ≤ ENNReal.ofReal (C * A ^ (-η)) := by
    obtain ⟨K, hK, h⟩ := first (η / 2) (by positivity)
    exact ⟨8 * K, by positivity, fun α A hA => slowSlopes_mass hK h1 (hDV α) hA (h α A · hA)⟩
  refine ⟨R, hR, g, D, V, μ, fun α => ⟨hg α, hs α, hb α, hμ α⟩, first, fun η h0 h1 => ?_,
    fun α => almost_every (hμ α).1
      (fun v hv => (sup α (D α) (V α) (hs α)).2 v (hv.trans rU)) fun η h0 h1 => ?_⟩
  · obtain ⟨C, hC, h⟩ := mass η h0 h1
    refine ⟨C, hC, fun α A hA => ⟨deriv (g α) '' slowSlopes (V α) R η A,
      image_mono (sep_subset _ _), ?_, fun v hv hE s hsA => ?_⟩⟩
    · exact (imageBound (g α) R (μ α) hR (hb α) (hμ α) _ (sep_subset _ _)).trans (h α A hA)
    · exact not_le.1 fun hle => hE ⟨v, ⟨hv, s, hsA, hle⟩, rfl⟩
  · obtain ⟨C, hC, h⟩ := mass η h0 h1
    exact ⟨C, hC, h α⟩

end TetrominoDeposition.Mix.PowerVelocity
