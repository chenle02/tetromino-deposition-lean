/-
Le Chen. T:goe-flat, step 5: the quadratic strips of the field, for the outputs and
for the inputs in an interval. The cost comparison on one slab and the quadratic order of the
speed give both on one event. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.CandidateTarget
public import TetrominoDeposition.Goe.CompactScale
import TetrominoDeposition.Goe.CandidateRewards
import TetrominoDeposition.Goe.CompactSlab
import TetrominoDeposition.Shells.Variables.PathMatch
import TetrominoDeposition.Goe.ConstantsSpeed
import TetrominoDeposition.Endgame.Table.Scale
import TetrominoDeposition.Shells.Dual.StandingClosure
import TetrominoDeposition.Cell.PowerUsesClosure
import TetrominoDeposition.Cell.Edge.Proof
import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Goe

open Cell (AxisZ)
open Shells
open Shells.Variables

/-! ### The dual of the speed -/

/-- The speed is convex. -/
lemma speed_convex {α : unitInterval} (hα : 0 < (α : ℝ)) {v : ℝ → ℝ}
    (hv : Mix.PhysicalSpeed.{0} α v) : ConvexOn ℝ univ v := by
  have h6 := Cell.zeroSlopeSaving.{0} Cell.Edge.edgeChord α hα
  obtain ⟨fm, -, ip⟩ := Endgame.moments_weights.{0} α hα
    (Cell.savingBand.{0} Cell.Edge.edgeChord α hα)
  obtain ⟨w, B₁, ν, σ, S, cv, sp, hS, ph, -⟩ := Endgame.common_scale α hα fm ip h6
  obtain rfl := physicalSpeed_unique hv (physicalSpeed_of hα cv)
  exact (Dual.dualStanding α v cv S ph).convex

/-- The dual Φ(T,z) is of order z²/T in a cone. -/
lemma dual_order {F : Shape} {S : Scales} {v : ℝ → ℝ} {B₀ c C p₀ : ℝ} (hF : F.Valid S v B₀)
    (cv : ConvexOn ℝ univ v) (hc : 0 < c) (hp : 0 < p₀)
    (k : ∀ p : ℝ, |p| ≤ p₀ → c * p ^ 2 ≤ v p - v 0 ∧ v p - v 0 ≤ C * p ^ 2) :
    ∃ c' C' r : ℝ, 0 < c' ∧ 0 < C' ∧ 0 < r ∧ ∀ T z : ℝ, 0 < T → |z| ≤ r * T →
      c' * (z ^ 2 / T) ≤ F.Φ T z ∧ F.Φ T z ≤ C' * (z ^ 2 / T) := by
  have hC : 0 < C := by
    obtain ⟨h1, h2⟩ := k p₀ (abs_of_pos hp).le
    exact hc.trans_le (le_of_mul_le_mul_right (h1.trans h2) (by positivity))
  have hs := hF.slope_pos
  refine ⟨1 / (4 * C), 1 / (4 * c), min (c * p₀) (2 * C * min p₀ F.slope), by positivity,
    by positivity, lt_min (by positivity) (mul_pos (by positivity) (lt_min hp hs)),
    fun T z hT hz => ⟨?_, ?_⟩⟩
  · set p := z / (2 * C * T) with hpd
    have h1 : |p| ≤ min p₀ F.slope := by
      rw [hpd, abs_div, abs_of_pos (show 0 < 2 * C * T by positivity),
        div_le_iff₀ (by positivity)]
      calc |z| ≤ (2 * C * min p₀ F.slope) * T :=
            hz.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hT.le)
        _ = _ := by ring
    have h2 := (k p (h1.trans (min_le_left _ _))).2
    have h3 := (hF.dual T z hT.le).1 ⟨p, abs_le.1 (h1.trans (min_le_right _ _)), rfl⟩
    refine le_trans ?_ h3
    have h4 := mul_le_mul_of_nonneg_left h2 hT.le
    have e : p * z - T * (C * p ^ 2) = 1 / (4 * C) * (z ^ 2 / T) := by
      rw [hpd]; field_simp; ring
    change _ ≤ p * z - T * (v p - v 0)
    linarith
  · refine (hF.dual T z hT.le).2 ?_
    rintro _ ⟨p, -, rfl⟩
    change p * z - T * (v p - v 0) ≤ _
    by_cases h : |p| ≤ p₀
    · have h1 := mul_le_mul_of_nonneg_left (k p h).1 hT.le
      have e : 1 / (4 * c) * (z ^ 2 / T) - (p * z - T * (c * p ^ 2)) =
          (z - 2 * c * T * p) ^ 2 / (4 * c * T) := by field_simp; ring
      have : 0 ≤ (z - 2 * c * T * p) ^ 2 / (4 * c * T) := by positivity
      linarith
    · have h0 : 0 < |p| := hp.trans (not_le.1 h)
      set s := p₀ / |p| with hsd
      have s0 : 0 < s := div_pos hp h0
      have s1 : s ≤ 1 := (div_le_one h0).2 (not_le.1 h).le
      have h1 := cv.2 (mem_univ p) (mem_univ 0) s0.le (sub_nonneg.2 s1) (by ring)
      simp only [smul_eq_mul, mul_zero, add_zero] at h1
      have h2 : |s * p| = p₀ := by rw [abs_mul, abs_of_pos s0, hsd, div_mul_cancel₀ _ h0.ne']
      have h3 := (k (s * p) h2.le).1
      rw [← sq_abs, h2] at h3
      have h4 : c * p₀ * |p| ≤ v p - v 0 := by
        have h5 : c * p₀ ^ 2 ≤ s * (v p - v 0) := by linarith
        rw [hsd, div_mul_eq_mul_div, le_div_iff₀ h0] at h5
        refine le_of_mul_le_mul_left ?_ hp
        linarith
      have h5 : p * z ≤ |p| * (c * p₀ * T) := (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (hz.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hT.le)) h0.le)
      have h6 := mul_le_mul_of_nonneg_left h4 hT.le
      have : 0 ≤ 1 / (4 * c) * (z ^ 2 / T) := by positivity
      linarith

/-! ### The rewards on one realization -/

/-- The cost comparison gives both bounds on a reward, at one pair of sites. -/
lemma reward_between {X : AxisZ} {S : Scales} {F : Shape} {c C y u L T s t : ℝ} {k : ℕ} {i j : ℤ}
    (H : Interior.CostComparison S c F (1 / 8) C k (-t) T y u X) (hT : t - s = T) (h0 : 0 < T)
    (hC : 0 ≤ C) (hB : 0 ≤ S.errB T) (hA0 : 0 ≤ Interior.allowance S T y u T j i)
    (hA : Interior.allowance S T y u T j i ≤ L) (hq : |(i : ℝ) - j| ≤ F.q * T)
    (hL : C * L ^ k ≤ T) :
    -(9 / 8 * F.Φ T (i - j)) - C * S.errB T * L ^ k ≤ cutReward X s t i j - c * T ∧
      cutReward X s t i j - c * T ≤ -(7 / 8 * F.Φ T (i - j)) + C * S.errB T * L ^ k := by
  obtain ⟨lo, up⟩ := H (before (-t)) (before (-s)) (.inl rfl) (.inl rfl)
    (by rw [time_before]) (by rw [time_before]; linarith)
    (by rw [time_before, time_before]; linarith) j i
  rw [time_before, time_before, show -s - -t = T by linarith] at lo up
  have pw : Interior.allowance S T y u T j i ^ k ≤ L ^ k := pow_le_pow_left₀ hA0 hA k
  have e1 := mul_le_mul_of_nonneg_left pw (mul_nonneg hC hB)
  have e2 := mul_le_mul_of_nonneg_left pw hC
  have upper : ∀ r ∈ cutRewards X s t i j,
      r ≤ c * T - 7 / 8 * F.Φ T (i - j) + C * S.errB T * L ^ k := by
    rintro _ ⟨p, hp, rfl⟩
    have h1 := lo p hp
    rw [cost_of_ends hp, hT] at h1
    change (p.reward : ℝ) ≤ _
    linarith
  obtain ⟨p, hp, h1⟩ := up hq (e2.trans hL)
  rw [cost_of_ends hp, hT] at h1
  have h2 : (p.reward : ℝ) ≤ cutReward X s t i j := le_csSup ⟨_, upper⟩ ⟨p, hp, rfl⟩
  have h3 : cutReward X s t i j ≤ _ := csSup_le ⟨_, p, hp, rfl⟩ upper
  constructor <;> linarith

/-- The allowance at a pair with one end near y. -/
lemma allowance_le {S : Scales} {T y u b₁ : ℝ} {i j : ℤ} (hu : 1 ≤ u) (hT : 1 ≤ T)
    (h0 : S.t₀ ≤ T) (hb : 0 < b₁) (hB : b₁ * root T ≤ S.B T)
    (h : |(i : ℝ) - y| ≤ 2 * root T ^ 2 ∨ |(j : ℝ) - y| ≤ 2 * root T ^ 2) :
    0 ≤ Interior.allowance S T y u T j i ∧
      Interior.allowance S T y u T j i ≤ (6 + 2 / b₁ ^ 2) * u := by
  have rT := root_pos (one_pos.trans_le hT)
  have hW : b₁ ^ 2 * root T ^ 2 ≤ S.errW T := by
    rw [Scales.errW, max_eq_right h0, Scales.W, width, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hB 2
  have W0 : 0 < S.errW T := lt_of_lt_of_le (by positivity) hW
  set q := min |(j : ℝ) - y| |(i : ℝ) - y| / S.errW T with hqd
  have q0 : 0 ≤ q := by positivity
  have q1 : q ≤ 2 / b₁ ^ 2 := by
    rw [hqd, div_le_div_iff₀ W0 (by positivity)]
    have : min |(j : ℝ) - y| |(i : ℝ) - y| ≤ 2 * root T ^ 2 :=
      h.elim ((min_le_right _ _).trans ·) ((min_le_left _ _).trans ·)
    calc min |(j : ℝ) - y| |(i : ℝ) - y| * b₁ ^ 2 ≤ 2 * root T ^ 2 * b₁ ^ 2 :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = 2 * (b₁ ^ 2 * root T ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hW (by norm_num)
  have e : T / max 1 T = 1 := by rw [max_eq_right hT, div_self (by linarith)]
  have l1 : Real.log (2 + 1) ≤ 3 := (Real.log_le_self (by norm_num)).trans (by norm_num)
  have l2 : Real.log (2 + q) ≤ 2 + q := Real.log_le_self (by linarith)
  have l3 : 0 ≤ Real.log (2 + 1 : ℝ) := Real.log_nonneg (by norm_num)
  have l4 : 0 ≤ Real.log (2 + q) := Real.log_nonneg (by linarith)
  unfold Interior.allowance
  rw [e, ← hqd]
  generalize 2 / b₁ ^ 2 = W at q1 ⊢
  constructor
  · linarith
  · have : (5 + W) * 1 ≤ (5 + W) * u :=
      mul_le_mul_of_nonneg_left hu (by linarith)
    have : (6 + W) * u = u + (5 + W) * u := by ring
    linarith

/-! ### The rewards at a point, with a rate that does not depend on the point -/

variable {T Ω : Type} [MeasurableSpace T] [MeasurableSpace Ω] {μ : Measure T}
  [IsProbabilityMeasure μ] {α : unitInterval} {N : T → ℤ → ℝ≥0 → ℕ} {A : T → ℤ × ℕ → Bool}
  {v : ℝ → ℝ} {n : ℕ → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {K : Ω → Field}

/-- The site of x at scale n. -/
def scaledSite (n x : ℝ) : ℤ := ⌊n ^ (2 / 3 : ℝ) * x⌋

/-- The two bounds of a strip at one point. -/
def InStrip (c C : ℝ) (k : ℕ) (h u x y r : ℝ) : Prop :=
  -(C * ((y - x) ^ 2 / h)) - C * h ^ (1 / 3 : ℝ) * u ^ k ≤ r ∧
    r ≤ -(c * ((y - x) ^ 2 / h)) + C * h ^ (1 / 3 : ℝ) * u ^ k

/-- On one event, at every point with one end in the interval, the reward is in the strip. -/
theorem rewards_strip (hα : 0 < (α : ℝ)) (hv : Mix.PhysicalSpeed.{0} α v)
    (hm : MarkedClocks α μ N A) (hl : Tendsto n atTop atTop) :
    ∃ (c C : ℝ) (k : ℕ), 0 < c ∧ 0 < C ∧ ∀ h a u : ℝ, 0 < h → 1 ≤ u →
      ∃ G : ℕ → Set (T × T),
        (∀ᶠ m in atTop, (μ.prod μ) (G m)ᶜ ≤ ENNReal.ofReal (C * Real.exp (-u))) ∧
        ∀ x y : ℝ, x ∈ Icc a (a + h ^ (2 / 3 : ℝ)) ∨ y ∈ Icc a (a + h ^ (2 / 3 : ℝ)) →
          ∀ᶠ m in atTop, ∀ w ∈ G m, InStrip c C k h u x y
            (rescaledReward (wholeAxis N A w) (v 0) (n m) 0 h (scaledSite (n m) x)
              (scaledSite (n m) y)) := by
  obtain ⟨S, ph, ⟨B₀, -, hcosts⟩, -, hcube⟩ := slabInputs α hα v hv T μ N A hm
  obtain ⟨b₁, b₂, t₁, hb₁, hb₂, hscale⟩ := scale_root ph.pos hcube
  obtain ⟨F, C₀, k, hF, hC₀, -, hcost⟩ := hcosts (1 / 8) ⟨by norm_num, by norm_num⟩
  obtain ⟨c₁, C₁, p₀, hc₁, hp₀, quad⟩ := quadratic_gain hα hv
  obtain ⟨c', C', r, hc', hC', hr, dual⟩ := dual_order hF (speed_convex hα hv) hc₁ hp₀ quad
  set Λ := 6 + 2 / b₁ ^ 2 with hΛ
  have Λ0 : 0 < Λ := by positivity
  set D := C₀ * b₂ * Λ ^ k with hD
  have D0 : 0 < D := by positivity
  have hq0 := hF.q_pos
  refine ⟨7 / 8 * c', 9 / 8 * C' + D + 1 + C₀, k, by positivity, by positivity,
    fun h a u hh hu => ?_⟩
  have nh : Tendsto (fun m => n m * h) atTop atTop := hl.atTop_mul_const hh
  have rh := root_pos hh
  refine ⟨fun m => {w | Interior.CostComparison S (v 0) F (1 / 8) C₀ k (-(n m * h)) (n m * h)
    ((scaledSite (n m) a : ℤ) : ℝ) u (wholeAxis N A w)}, ?_, fun x y hxy => ?_⟩
  · filter_upwards [nh.eventually_ge_atTop S.t₀] with m h1
    have := hcost (n m * h) h1 (-(n m * h)) (scaledSite (n m) a) u hu
    rw [Measure.real, ← ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)]
      at this
    refine this.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  · -- the rate at the point
    let i (m : ℕ) : ℤ := scaledSite (n m) x
    let j (m : ℕ) : ℤ := scaledSite (n m) y
    let d (m : ℕ) : ℝ := (i m : ℝ) / n m ^ (2 / 3 : ℝ) - (j m : ℝ) / n m ^ (2 / 3 : ℝ)
    have dl : Tendsto d atTop (𝓝 (x - y)) := (floor_site hl x).sub (floor_site hl y)
    have ql : Tendsto (fun m => d m ^ 2 / h) atTop (𝓝 ((x - y) ^ 2 / h)) :=
      (dl.pow 2).div_const h
    have big : Tendsto (fun m => root (n m)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp hl
    have cone (ρ : ℝ) (hρ : 0 < ρ) : ∀ᶠ m in atTop, |d m| ≤ ρ * h * root (n m) := by
      have h1 : ∀ᶠ m in atTop, |d m| < |x - y| + 1 := (dl.abs).eventually_lt_const (by linarith)
      filter_upwards [h1, (big.const_mul_atTop (show 0 < ρ * h by positivity)).eventually_ge_atTop
        (|x - y| + 1)] with m h1 h2
      exact h1.le.trans h2
    have near1 : ∀ᶠ m in atTop, C' * (9 / 8) * (d m ^ 2 / h) ≤
        C' * (9 / 8) * ((x - y) ^ 2 / h) + root h :=
      ((ql.const_mul _).eventually_lt_const (by linarith)).mono fun _ h => h.le
    have near2 : ∀ᶠ m in atTop, c' * (7 / 8) * ((x - y) ^ 2 / h) - root h ≤
        c' * (7 / 8) * (d m ^ 2 / h) :=
      ((ql.const_mul _).eventually_const_lt (by linarith)).mono fun _ h => h.le
    filter_upwards [hl.eventually_gt_atTop 0, nh.eventually_ge_atTop S.t₀,
      nh.eventually_ge_atTop t₁, nh.eventually_ge_atTop 1,
      nh.eventually_ge_atTop (C₀ * (Λ * u) ^ k), cone r hr, cone F.q hq0, near1, near2]
      with m n0 g1 g2 g3 g4 g5 g6 g7 g8 w hw
    set ρ := root (n m) with hρ
    have ρ0 : 0 < ρ := root_pos n0
    have ρ3 : ρ ^ 3 = n m := root_cube n0.le
    have ρ2 : n m ^ (2 / 3 : ℝ) = ρ ^ 2 := root_sq n0.le
    have rT : root (n m * h) = ρ * root h := root_mul n0.le hh.le
    have T0 : 0 < n m * h := mul_pos n0 hh
    have dz : (i m : ℝ) - j m = d m * ρ ^ 2 := by
      simp only [d]; rw [ρ2]; field_simp
    have az : |(i m : ℝ) - j m| = |d m| * ρ ^ 2 := by
      rw [dz, abs_mul, abs_of_pos (pow_pos ρ0 2)]
    have inside (σ : ℝ) (hσ : |d m| ≤ σ * h * ρ) : |(i m : ℝ) - j m| ≤ σ * (n m * h) := by
      rw [az]
      calc |d m| * ρ ^ 2 ≤ σ * h * ρ * ρ ^ 2 := mul_le_mul_of_nonneg_right hσ (by positivity)
        _ = σ * (ρ ^ 3 * h) := by ring
        _ = _ := by rw [ρ3]
    obtain ⟨B1, B2⟩ := hscale _ g2
    have R1 : 1 ≤ root (n m * h) := by
      have := root_mono zero_le_one g3
      rwa [root, Real.one_rpow] at this
    have near {z : ℝ} (hz : z ∈ Icc a (a + h ^ (2 / 3 : ℝ))) :
        |((scaledSite (n m) z : ℤ) : ℝ) - (scaledSite (n m) a : ℤ)| ≤
          2 * root (n m * h) ^ 2 := by
      have e : n m ^ (2 / 3 : ℝ) * h ^ (2 / 3 : ℝ) = root (n m * h) ^ 2 := by
        rw [root_sq n0.le, root_sq hh.le, rT]; ring
      have p2 : 0 ≤ n m ^ (2 / 3 : ℝ) := by positivity
      have f1 := Int.floor_le (n m ^ (2 / 3 : ℝ) * z)
      have f2 := Int.lt_floor_add_one (n m ^ (2 / 3 : ℝ) * z)
      have f3 := Int.floor_le (n m ^ (2 / 3 : ℝ) * a)
      have f4 := Int.lt_floor_add_one (n m ^ (2 / 3 : ℝ) * a)
      have f5 := mul_le_mul_of_nonneg_left hz.1 p2
      have f6 := mul_le_mul_of_nonneg_left hz.2 p2
      rw [mul_add, e] at f6
      have f7 : 1 ≤ root (n m * h) ^ 2 := one_le_pow₀ R1
      unfold scaledSite
      rw [abs_le]
      constructor <;> linarith
    obtain ⟨A0, A1⟩ := allowance_le (i := i m) (j := j m) hu g3 g1 hb₁ B1 (hxy.imp near near)
    have eB : S.errB (n m * h) = S.B (n m * h) := by rw [Scales.errB, max_eq_right g1]
    have B0 : 0 ≤ S.errB (n m * h) := by rw [eB]; exact (ph.pos _ T0).le
    obtain ⟨lo, up⟩ := reward_between (s := n m * 0) (t := n m * h) hw (by ring) T0
      (by linarith) B0 A0 A1 (inside _ g6) g4
    obtain ⟨D1, D2⟩ := dual (n m * h) ((i m : ℝ) - j m) T0 (inside _ g5)
    have ez : ((i m : ℝ) - j m) ^ 2 / (n m * h) = d m ^ 2 / h * ρ := by
      rw [dz, ← ρ3]; field_simp
    rw [ez] at D1 D2
    have err : C₀ * S.errB (n m * h) * (Λ * u) ^ k ≤ D * root h * u ^ k * ρ := by
      rw [eB, mul_pow]
      calc C₀ * S.B (n m * h) * (Λ ^ k * u ^ k)
          ≤ C₀ * (b₂ * root (n m * h)) * (Λ ^ k * u ^ k) := by gcongr
        _ = _ := by rw [rT, hD]; ring
    have uk : 1 ≤ u ^ k := one_le_pow₀ hu
    have rhu : root h ≤ root h * u ^ k := le_mul_of_one_le_right rh.le uk
    have sq : (y - x) ^ 2 = (x - y) ^ 2 := by ring
    have q0 : 0 ≤ (x - y) ^ 2 / h := by positivity
    have extra : 0 ≤ (D + 1 + C₀) * ((x - y) ^ 2 / h) := by positivity
    have extra' : 0 ≤ (9 / 8 * C' + C₀) * (root h * u ^ k) := by positivity
    have form : rescaledReward (wholeAxis N A w) (v 0) (n m) 0 h (i m) (j m) =
        (cutReward (wholeAxis N A w) (n m * 0) (n m * h) (i m) (j m) - v 0 * (n m * h)) / ρ := by
      rw [rescaledReward, sub_zero, mul_assoc]; rfl
    change InStrip _ _ _ _ _ _ _ (rescaledReward (wholeAxis N A w) (v 0) (n m) 0 h (i m) (j m))
    rw [form, InStrip, sq, le_div_iff₀ ρ0, div_le_iff₀ ρ0]
    change (-(_ * _) - _ * root h * _) * ρ ≤ _ ∧ _ ≤ (-(_ * _) + _ * root h * _) * ρ
    constructor
    · have : -((9 / 8 * C' + D + 1 + C₀) * ((x - y) ^ 2 / h)) -
          (9 / 8 * C' + D + 1 + C₀) * root h * u ^ k ≤
          -(C' * (9 / 8) * (d m ^ 2 / h)) - D * root h * u ^ k := by linarith
      have := mul_le_mul_of_nonneg_right this ρ0.le
      linarith
    · have : -(c' * (7 / 8) * (d m ^ 2 / h)) + D * root h * u ^ k ≤
          -(7 / 8 * c' * ((x - y) ^ 2 / h)) + (9 / 8 * C' + D + 1 + C₀) * root h * u ^ k := by
        linarith
      have := mul_le_mul_of_nonneg_right this ρ0.le
      linarith

/-! ### The strips of the field -/

/-- Both strips on one event. -/
theorem field_strip (hα : 0 < (α : ℝ)) (hv : Mix.PhysicalSpeed.{0} α v)
    (hm : MarkedClocks α μ N A) (hl : Tendsto n atTop atTop)
    (H : LatticeLimit μ N A (v 0) n P K)
    (cont : ∀ ω, ContinuousOn (fun p : (ℝ × ℝ) × ℝ × ℝ => K ω p.1.1 p.1.2 p.2.1 p.2.2)
      {p | p.1.1 < p.2.1}) :
    ∃ (c C : ℝ) (k : ℕ), 0 < c ∧ 0 < C ∧ ∀ h a u : ℝ, 0 < h → 1 ≤ u →
      P {ω | ¬ ∀ x y : ℝ, x ∈ Icc a (a + h ^ (2 / 3 : ℝ)) ∨ y ∈ Icc a (a + h ^ (2 / 3 : ℝ)) →
        InStrip c C k h u x y (K ω 0 x h y)} ≤ ENNReal.ofReal (C * Real.exp (-u)) := by
  obtain ⟨c, C, k, hc, hC, key⟩ := rewards_strip hα hv hm hl
  refine ⟨c, C, k, hc, hC, fun h a u hh hu => ?_⟩
  obtain ⟨G, hG, near⟩ := key h a u hh hu
  let I := Icc a (a + h ^ (2 / 3 : ℝ))
  let E := {p : ℝ × ℝ // p.1 ∈ I ∨ p.2 ∈ I}
  have : Nonempty E := ⟨⟨(a, a), .inl ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩⟩⟩
  let q : ℕ → E := TopologicalSpace.denseSeq E
  let bad (l : ℕ) : Set Ω := {ω | ¬ InStrip c C k h u (q l).1.1 (q l).1.2
    (K ω 0 (q l).1.1 h (q l).1.2)}
  have cover : {ω | ¬ ∀ x y : ℝ, x ∈ I ∨ y ∈ I → InStrip c C k h u x y (K ω 0 x h y)} ⊆
      ⋃ l, bad l := by
    intro ω hω
    by_contra hn
    refine hω fun x y hxy => ?_
    have good (l : ℕ) : InStrip c C k h u (q l).1.1 (q l).1.2 (K ω 0 (q l).1.1 h (q l).1.2) := by
      by_contra hb
      exact hn (mem_iUnion.2 ⟨l, hb⟩)
    have cK : Continuous fun p : E => K ω 0 p.1.1 h p.1.2 :=
      (cont ω).comp_continuous (f := fun p : E => (((0 : ℝ), p.1.1), h, p.1.2)) (by fun_prop)
        fun _ => hh
    refine (TopologicalSpace.denseRange_denseSeq E).induction_on
      (p := fun p : E => InStrip c C k h u p.1.1 p.1.2 (K ω 0 p.1.1 h p.1.2)) ⟨(x, y), hxy⟩ ?_ good
    unfold InStrip
    exact (isClosed_le (by fun_prop) cK).inter (isClosed_le cK (by fun_prop))
  refine (measure_mono cover).trans ?_
  rw [measure_iUnion_eq_iSup_accumulate]
  refine iSup_le fun L => ?_
  -- finitely many points
  let lo (l : Fin (L + 1)) : ℝ :=
    -(C * (((q l).1.2 - (q l).1.1) ^ 2 / h)) - C * h ^ (1 / 3 : ℝ) * u ^ k
  let hi (l : Fin (L + 1)) : ℝ :=
    -(c * (((q l).1.2 - (q l).1.1) ^ 2 / h)) + C * h ^ (1 / 3 : ℝ) * u ^ k
  let O : Set (Fin (L + 1) → ℝ) := ⋃ l, ({f | f l < lo l} ∪ {f | hi l < f l})
  have hO : IsOpen O := isOpen_iUnion fun l =>
    (isOpen_lt (continuous_apply l) continuous_const).union
      (isOpen_lt continuous_const (continuous_apply l))
  have outside {l : Fin (L + 1)} {r : ℝ}
      (hr : ¬ InStrip c C k h u (q l).1.1 (q l).1.2 r) : r < lo l ∨ hi l < r := by
    rcases not_and_or.1 hr with h | h
    · exact .inl (not_le.1 h)
    · exact .inr (not_le.1 h)
  have lim := rewards_limit hα hm H (ι := Fin (L + 1)) (s := fun _ => 0) (t := fun _ => h)
    (x := fun l => (q l).1.1) (y := fun l => (q l).1.2) (fun _ => hh)
    (a := fun m l => scaledSite (n m) (q l).1.1) (b := fun m l => scaledSite (n m) (q l).1.2)
    (fun l => floor_site hl _) fun l => floor_site hl _
  have open_le := ProbabilityMeasure.le_liminf_measure_open_of_tendsto lim.tendsto hO
  have h1 : P (accumulate bad L) ≤ P.map (fun ω l => K ω 0 (q (l : Fin (L + 1))).1.1 h (q l).1.2) O := by
    rw [Measure.map_apply_of_aemeasurable lim.aemeasurable_limit hO.measurableSet]
    refine measure_mono fun ω hω => ?_
    obtain ⟨l, hl', hb⟩ := mem_accumulate.1 hω
    exact mem_iUnion.2 ⟨⟨l, Nat.lt_succ_of_le hl'⟩, outside hb⟩
  refine h1.trans (open_le.trans ?_)
  rw [← liminf_const (f := (atTop : Filter ℕ)) (ENNReal.ofReal (C * Real.exp (-u)))]
  refine liminf_le_liminf ?_
  have all : ∀ᶠ m in atTop, ∀ l : Fin (L + 1), ∀ w ∈ G m, InStrip c C k h u (q l).1.1 (q l).1.2
      (rescaledReward (wholeAxis N A w) (v 0) (n m) 0 h (scaledSite (n m) (q l).1.1)
        (scaledSite (n m) (q l).1.2)) := eventually_all.2 fun l => near _ _ (q l).2
  filter_upwards [hG, all] with m g1 g2
  change Measure.map _ (μ.prod μ) O ≤ _
  rw [Measure.map_apply_of_aemeasurable (lim.forall_aemeasurable m) hO.measurableSet]
  refine (measure_mono (t := (G m)ᶜ) fun w hw hg => ?_).trans g1
  obtain ⟨l, hl'⟩ := mem_iUnion.1 hw
  have := g2 l w hg
  rcases hl' with h | h
  · exact absurd this.1 (not_le.2 h)
  · exact absurd this.2 (not_le.2 h)

/-- **The strips**, for the outputs in an interval and for the inputs in an interval. -/
theorem field_strips (hα : 0 < (α : ℝ)) (hv : Mix.PhysicalSpeed.{0} α v)
    (hm : MarkedClocks α μ N A) (hl : Tendsto n atTop atTop)
    (H : LatticeLimit μ N A (v 0) n P K)
    (cont : ∀ ω, ContinuousOn (fun p : (ℝ × ℝ) × ℝ × ℝ => K ω p.1.1 p.1.2 p.2.1 p.2.2)
      {p | p.1.1 < p.2.1}) :
    QuadraticStrip P (stepsOf K) ∧ QuadraticStrip P (transposed (stepsOf K)) := by
  obtain ⟨c, C, k, hc, hC, key⟩ := field_strip hα hv hm hl H cont
  constructor
  · refine ⟨c, C, k, hc, hC, fun h a u hh hu => le_trans (measure_mono ?_) (key h a u hh hu)⟩
    exact fun ω hω hn => hω fun y hy x => hn x y (.inr hy)
  · refine ⟨c, C, k, hc, hC, fun h a u hh hu => le_trans (measure_mono ?_) (key h a u hh hu)⟩
    refine fun ω hω hn => hω fun y hy x => ?_
    have := hn y x (.inl hy)
    rw [InStrip, show (x - y) ^ 2 = (y - x) ^ 2 by ring] at this
    exact this

end TetrominoDeposition.Goe
