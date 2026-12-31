/-
Le Chen. Proof of L:mix-a36, `UniformLongJoins`. Two end intervals of
length √M r are joined by L:mix-a35, and between them the walk follows a straight line. For M
< 16 the bound is trivial. The rate and its exponent are chosen before the slope of the line.
Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Joins.AllPairs
public import TetrominoDeposition.Mix.Joins.Line
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal NNReal

namespace TetrominoDeposition.Mix.Joins

open Graphical Cell Ring.Join
open Ages (Diagram)

universe v

/-! ### Arithmetic -/

/-- The number of steps per unit of M that makes the line slow enough. -/
lemma line_count {c b D R : ℝ} (hc : 0 < c) (hb : b < 1/2) (hD : 1 ≤ D) :
    ∃ K : ℝ, 1 ≤ K ∧ 4 / c ≤ K ∧ R ^ 2 * (4 * K) ^ (2 * b) ≤ c * K / (2 * D) := by
  have hD0 : 0 < D := by linarith
  obtain ⟨m₀, h1, h2⟩ := stage_rate (A := R ^ 2 * 2 ^ (2 * b)) (c := 2 * c / D) (b := b)
    (by positivity) (by positivity) hb
  refine ⟨max m₀ (4 / c), h1.trans (le_max_left _ _), le_max_right _ _, ?_⟩
  set K := max m₀ (4 / c)
  have hK : 0 < K := by linarith [h1.trans (le_max_left m₀ (4 / c))]
  have e : (4 * K) ^ (2 * b) = 2 ^ (2 * b) * (2 * K) ^ (2 * b) := by
    rw [show 4 * K = 2 * (2 * K) by ring, Real.mul_rpow (by norm_num) (by positivity)]
  calc R ^ 2 * (4 * K) ^ (2 * b) = R ^ 2 * 2 ^ (2 * b) * (2 * K) ^ (2 * b) := by rw [e]; ring
    _ ≤ 2 * c / D * K / 4 := h2 K (le_max_left _ _)
    _ = c * K / (2 * D) := by field_simp; ring

/-- The lengths: two ends of length √M r and m steps of length l in between. -/
lemma line_lengths {K M r t₁ : ℝ} (hK : 1 ≤ K) (hM : 16 ≤ M) (hr0 : 0 < r) (hr : 4 * K * t₁ ≤ r) :
    ∃ (m : ℕ) (l : ℝ), K * M ≤ m ∧ (m : ℝ) ≤ 2 * (K * M) ∧ m * l = M * r - 2 * (√M * r) ∧
      t₁ ≤ l ∧ 0 < l ∧ l ≤ r ∧ r / l ≤ 4 * K ∧ 4 ≤ √M ∧ 2 * (√M * r) ≤ M * r / 2 := by
  have hK0 : 0 < K := by linarith
  have hM0 : 0 ≤ M := by linarith
  have sq : √M * √M = M := Real.mul_self_sqrt hM0
  have h4 : 4 ≤ √M := by
    rw [show (4 : ℝ) = √16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hM
  have h2h : 2 * (√M * r) ≤ M * r / 2 := by
    have a1 : 4 * √M ≤ √M * √M := mul_le_mul_of_nonneg_right h4 (by linarith)
    have a2 := mul_le_mul_of_nonneg_right a1 hr0.le
    rw [sq] at a2
    linarith
  set m : ℕ := ⌈K * M⌉₊
  have hm1 : K * M ≤ m := Nat.le_ceil _
  have hKM : 1 ≤ K * M := by nlinarith
  have hm2 : (m : ℝ) ≤ 2 * (K * M) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ K * M by positivity)
    linarith
  have hm0 : 0 < (m : ℝ) := by linarith
  have hq : 0 < √M * r := by positivity
  have hMr : 0 < M * r := by positivity
  have lo : r / (4 * K) ≤ (M * r - 2 * (√M * r)) / m := by
    rw [div_le_div_iff₀ (by positivity) hm0]
    calc r * m ≤ r * (2 * (K * M)) := mul_le_mul_of_nonneg_left hm2 hr0.le
      _ = M * r / 2 * (4 * K) := by ring
      _ ≤ (M * r - 2 * (√M * r)) * (4 * K) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have l0 : 0 < (M * r - 2 * (√M * r)) / m := lt_of_lt_of_le (by positivity) lo
  refine ⟨m, (M * r - 2 * (√M * r)) / m, hm1, hm2, mul_div_cancel₀ _ hm0.ne', ?_, l0, ?_, ?_,
    h4, h2h⟩
  · refine le_trans ?_ lo
    rw [le_div_iff₀ (by positivity)]
    linarith
  · rw [div_le_iff₀ hm0]
    calc M * r - 2 * (√M * r) ≤ M * r := by linarith
      _ ≤ K * M * r := by nlinarith
      _ ≤ m * r := mul_le_mul_of_nonneg_right hm1 hr0.le
      _ = r * m := by ring
  · rw [div_le_iff₀ l0]
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * K)).1 lo
    linarith

/-- One step of the line is short enough for the walk. -/
lemma line_slow {B : ℝ → ℝ} {t₀ a b R c D K M l r z₁ z₂ : ℝ} {m : ℕ} (hR : Ratios B t₀ a b R)
    (hc : 0 < c) (hD : 1 ≤ D) (hM : 0 < M) (hK : 1 ≤ K)
    (rate : R ^ 2 * (4 * K) ^ (2 * b) ≤ c * K / (2 * D)) (hl : t₀ ≤ l) (hlr : l ≤ r)
    (hrl : r / l ≤ 4 * K) (hm : K * M ≤ m) (hz : |z₁ - z₂| ≤ D * M * B r ^ 2) (i : ℕ) :
    |(z₂ + ((i + 1 : ℕ) : ℝ) / m * (z₁ - z₂)) - (z₂ + (i : ℝ) / m * (z₁ - z₂))| ≤
      c * B l ^ 2 / 2 := by
  have hl0 : 0 < l := by linarith [hR.1]
  have hb0 : 0 < b := hR.2.1.trans hR.2.2.1
  have hBl := hR.2.2.2.2.2.1 l hl
  have hm0 : 0 < (m : ℝ) := lt_of_lt_of_le (by positivity) hm
  have hD0 : 0 < D := by linarith
  have q := ratio_sq_up hR hl hlr
  rw [div_le_iff₀ (by positivity)] at q
  have q2 : (r / l) ^ (2 * b) ≤ (4 * K) ^ (2 * b) :=
    Real.rpow_le_rpow (div_nonneg (by linarith) hl0.le) hrl (by linarith)
  have step : B r ^ 2 ≤ c * K / (2 * D) * B l ^ 2 := by
    calc B r ^ 2 ≤ R ^ 2 * (r / l) ^ (2 * b) * B l ^ 2 := q
      _ ≤ R ^ 2 * (4 * K) ^ (2 * b) * B l ^ 2 := by gcongr
      _ ≤ _ := by gcongr
  have e1 : (z₂ + ((i + 1 : ℕ) : ℝ) / m * (z₁ - z₂)) - (z₂ + (i : ℝ) / m * (z₁ - z₂)) =
      (z₁ - z₂) / m := by
    push_cast; field_simp; ring
  rw [e1, abs_div, abs_of_pos hm0, div_le_iff₀ hm0]
  calc |z₁ - z₂| ≤ D * M * B r ^ 2 := hz
    _ ≤ D * M * (c * K / (2 * D) * B l ^ 2) := by gcongr
    _ = c * B l ^ 2 / 2 * (K * M) := by field_simp
    _ ≤ c * B l ^ 2 / 2 * m := by gcongr

/-- The scale at the length √M r. -/
lemma scale_far {B : ℝ → ℝ} {t₀ a b R q r : ℝ} (hR : Ratios B t₀ a b R) (hr : t₀ ≤ r)
    (hq : 1 ≤ q) : B (q * r) ≤ q * B r := by
  have hr0 : 0 < r := by linarith [hR.1]
  have hB := hR.2.2.2.2.2.1 r hr
  have p := (hR.2.2.2.2.2.2.2 r (q * r) hr (le_mul_of_one_le_left hr0.le hq)).2.2
  rw [div_le_iff₀ hB, mul_div_cancel_right₀ _ hr0.ne'] at p
  have hs : √q ≤ q := by
    calc √q ≤ √(q ^ 2) := Real.sqrt_le_sqrt (le_self_pow₀ hq two_ne_zero)
      _ = q := Real.sqrt_sq (by linarith)
  exact p.trans (mul_le_mul_of_nonneg_right hs hB.le)

/-- The width at the ends against the width of one step. -/
lemma far_tail {B : ℝ → ℝ} {t₀ a b R lam l r M ν c₀ : ℝ} (hR : Ratios B t₀ a b R)
    (hlam : 0 < lam) (hl : t₀ ≤ l) (hl0 : 0 < l) (hlr : l ≤ r) (hM : 1 ≤ M) (hq : 1 ≤ √M)
    (hν : ν ≤ a) (hc₀ : c₀ ≤ lam / R ^ 2) :
    c₀ * M ^ ν ≤ lam * (B (√M * r) ^ 2 / B l ^ 2) := by
  have hM0 : 0 ≤ M := by linarith
  have ha := hR.2.1
  have hR1 := hR.2.2.2.2.1
  have p1 := ratio_sq_down hR hl (hlr.trans (le_mul_of_one_le_left (by linarith) hq))
  have p2 : √M ≤ √M * r / l := by
    rw [le_div_iff₀ hl0]; exact mul_le_mul_of_nonneg_left hlr (by linarith)
  have p3 : √M ^ (2 * a) ≤ (√M * r / l) ^ (2 * a) :=
    Real.rpow_le_rpow (by positivity) p2 (by linarith)
  have p4 : √M ^ (2 * a) = M ^ a := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hM0]; congr 1; ring
  have p5 : M ^ ν ≤ M ^ a := Real.rpow_le_rpow_of_exponent_le hM hν
  have p6 : M ^ a / R ^ 2 ≤ B (√M * r) ^ 2 / B l ^ 2 := by
    rw [← p4]; exact le_trans (div_le_div_of_nonneg_right p3 (by positivity)) p1
  calc c₀ * M ^ ν ≤ lam / R ^ 2 * M ^ a :=
        mul_le_mul hc₀ p5 (Real.rpow_nonneg hM0 _) (by positivity)
    _ = lam * (M ^ a / R ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left p6 hlam.le

/-- The cost of the two ends and the line. -/
lemma far_cost {c L K J Br Bl Bh q M m C : ℝ} (hc : 0 < c) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hJ : 0 ≤ J) (hBl : 0 ≤ Bl) (hBr : 1 ≤ Br) (hBlr : Bl ≤ Br) (hBh : Bh ≤ q * Br)
    (hq : q * q = M) (hq0 : 0 ≤ q)
    (hM : 1 ≤ M) (hm : m ≤ 2 * (K * M)) (hC : 2 * J + (2 * K * L + 1) / c + 1 ≤ C) :
    2 * (J * Bh * q) + Bl / c * (m * L + M) + 1 ≤ C * M * Br := by
  have hM0 : 0 ≤ M := by linarith
  have q1 : J * Bh * q ≤ J * M * Br := by
    have := mul_le_mul_of_nonneg_left hBh (by positivity : (0 : ℝ) ≤ J * q)
    rw [← hq]; linarith
  have a1 : m * L + M ≤ (2 * K * L + 1) * M := by
    have := mul_le_mul_of_nonneg_right hm hL
    linarith
  have a2 : Bl / c * (m * L + M) ≤ Br / c * ((2 * K * L + 1) * M) :=
    (mul_le_mul_of_nonneg_left a1 (div_nonneg hBl hc.le)).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hBlr hc.le) (by positivity))
  have a3 : Br / c * ((2 * K * L + 1) * M) = (2 * K * L + 1) / c * (M * Br) := by ring
  have q3 : 1 ≤ M * Br := one_le_mul_of_one_le_of_one_le hM hBr
  have q5 := mul_le_mul_of_nonneg_right hC (by linarith : 0 ≤ M * Br)
  linarith

/-! ### Two ends and the line -/

/-- An age just below the upper end of an interval. -/
lemma age_below {S : Type v} [MeasurableSpace S] (X : Diagram S) (f : ℝ) {h : ℝ} (hh : 0 < h) :
    ∃ f', f - h ≤ f' ∧ f' < f ∧ (f - f') * (X.speed 0 + X.drift) ≤ 1 := by
  set W := |X.speed 0 + X.drift| + 1
  have hW : 0 < W := by positivity
  have h6 : 0 < min h (1 / W) := lt_min hh (by positivity)
  refine ⟨f - min h (1 / W), by linarith [min_le_left h (1 / W)], by linarith, ?_⟩
  have h7 : X.speed 0 + X.drift ≤ W := by linarith [le_abs_self (X.speed 0 + X.drift)]
  calc (f - (f - min h (1 / W))) * (X.speed 0 + X.drift)
      = min h (1 / W) * (X.speed 0 + X.drift) := by ring
    _ ≤ min h (1 / W) * W := mul_le_mul_of_nonneg_left h7 h6.le
    _ ≤ 1 / W * W := mul_le_mul_of_nonneg_right (min_le_right _ _) hW.le
    _ = 1 := div_mul_cancel₀ _ hW.ne'

/-- If both ends are joined and the line is followed, the two bins are joined. -/
lemma bins_of_good {S : Type v} [MeasurableSpace S] (X : Diagram S) {ω : S}
    {e h H Ah A K T z₁ z₂ : ℝ} {x₀ : ℤ} (hn : regular (X.N ω)) (he : 0 ≤ e) (hh : 0 < h)
    (hH : 0 ≤ H) (hA : 1 ≤ A) (hAh : A ≤ Ah) (hx₀ : |(x₀ : ℝ) - z₂| ≤ 1)
    (low : ω ∈ joinsNear X e h Ah 1 K z₁) (up : ω ∈ joinsNear X (e + h + H) h Ah 1 K z₂)
    (mid : ∃ w : ℤ, |z₁ - w| < Ah ^ 2 ∧ Linked X (e + h) H x₀ w T ω) :
    ω ∈ joinsBins X e (e + h + H + h) A (2 * K + T + 1) z₁ z₂ := by
  intro x y hx hy
  obtain ⟨w, hw, mid⟩ := mid
  obtain ⟨f, f1, f2, f3⟩ := age_below X (e + h + H + h) (half_pos hh)
  have h1 : A ^ 2 ≤ Ah ^ 2 := by gcongr
  have h2 : 1 ≤ A ^ 2 := one_le_pow₀ hA
  have a1 := linked_of_connects (low e (e + h) w y le_rfl (by linarith) (by linarith)
    (by linarith) (by rw [abs_sub_comm]; linarith) (by linarith))
  have a3 := linked_of_connects (up (e + h + H) f x x₀ le_rfl (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith))
  rw [add_sub_cancel_left] at a1
  have b1 := Linked.trans (s := e + h) (p := H) (q := f - (e + h + H)) hH (by linarith) a3 mid
  have b2 := Linked.trans (s := e) (p := h) (q := H + (f - (e + h + H))) hh.le (by linarith) b1 a1
  have b3 := connects_below hn he (by linarith : e ≤ f) f2 (by convert b2 using 1; ring) f3
  convert b3 using 1
  ring

/-! ### The bound -/

/-- **L:mix-a36.** -/
theorem uniformLongJoins (hs : UniformScale.{v}) (hr : UniformPowerRatio.{v})
    (hdir : UniformDirections.{v}) : UniformLongJoins.{v} := by
  obtain ⟨c, Cs, s₀, hc, hCs, -, rules⟩ := rules_exist hdir
  obtain ⟨t₀, a, b, R, ht₀, ha, hab, hb, hR1, scale, -⟩ := linked_scale hs hr hdir
  obtain ⟨k, hk, ends⟩ := uniformJoins hs hr hdir
  obtain ⟨J, hJ1, ends⟩ := ends 1 le_rfl
  have hCs0 : 0 < Cs := by linarith
  set lam := followLam c Cs with hlam
  have hlam0 : 0 < lam := followLam_pos hc hCs0
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set ν' : ℝ := 1 / (2 * k) with hν'
  have hν'0 : 0 < ν' := by positivity
  set ν := min ν' a with hν
  have hν0 : 0 < ν := lt_min hν'0 ha
  have hν2 : ν ≤ 1 / 2 := (min_le_right _ _).trans (by linarith)
  set c₀ := min 1 (lam / R ^ 2) with hc₀
  have hc₀0 : 0 < c₀ := lt_min one_pos (by positivity)
  refine ⟨c₀, ν, hc₀0, hν0, hν2, fun D hD => ?_⟩
  obtain ⟨K, hK1, hK4, rate⟩ := line_count (R := R) hc hb hD
  have hK0 : 0 < K := by linarith
  set Kf := (followK c Cs).toReal with hKf
  have hKf0 : 0 ≤ Kf := ENNReal.toReal_nonneg
  set L := Real.log (max Cs 1) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (le_max_right _ _)
  set Cp := 2 * J + Kf + 1 with hCp
  set Cc := 2 * J + (2 * K * L + 1) / c + 1 with hCc
  have hCp1 : 1 ≤ Cp := by linarith
  have hCp0 : 0 < Cp := by linarith
  set C := max (max Cp Cc) (exp (c₀ * 16 ^ ν)) with hC
  have hC1 : 1 ≤ C := hCp1.trans ((le_max_left _ _).trans (le_max_left _ _))
  set t₁ := max t₀ s₀ with ht₁
  set r₀ := max (4 * K * t₁) J with hr₀
  refine ⟨C, r₀, hC1, hJ1.trans (le_max_right _ _), fun S _ X r A M e z₁ z₂ hr hM hA he hz => ?_⟩
  have hM0 : 0 ≤ M := by linarith
  by_cases hM16 : M < 16
  · have hpow : M ^ ν ≤ (16 : ℝ) ^ ν := Real.rpow_le_rpow hM0 hM16.le hν0.le
    calc X.law.real _ ≤ 1 := measureReal_le_one
      _ ≤ exp (c₀ * 16 ^ ν) * exp (-(c₀ * M ^ ν)) := by
          rw [← Real.exp_add]
          have := mul_le_mul_of_nonneg_left hpow hc₀0.le
          exact Real.one_le_exp (by linarith)
      _ ≤ C * exp (-(c₀ * M ^ ν)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  replace hM16 : 16 ≤ M := not_lt.1 hM16
  obtain ⟨B, hBs⟩ := scale S X
  have hR := hBs.1
  have hrJ : J ≤ r := (le_max_right _ _).trans hr
  have hr0 : 0 < r := by linarith
  obtain ⟨m, l, hm1, hm2, hml, hl₁, hl0, hlr, hrl, hq4, h2h⟩ :=
    line_lengths hK1 hM16 hr0 ((le_max_left _ _).trans hr)
  obtain ⟨F, hF⟩ := rules X.α t₁ B X.pos (le_max_right _ _)
  have hl : t₀ ≤ l := (le_max_left _ _).trans hl₁
  set q := √M with hq
  have hqq : q * q = M := Real.mul_self_sqrt hM0
  set h := q * r with hh
  have hrh : r ≤ h := le_mul_of_one_le_left hr0.le (by linarith)
  have hh0 : 0 < h := by linarith
  have hr' : t₀ ≤ r := hl.trans hlr
  have hh' : t₀ ≤ h := hr'.trans hrh
  have hAB : A = B r := (hBs.2 r hr').2.2 A hA
  subst hAB
  have hBl1 := (hBs.2 l hl).1.1
  have hBl : 0 < B l := by linarith
  have hBr1 := hA.1
  have mono := hR.2.2.2.2.2.2.1
  have hBlr : B l ≤ B r := mono hl hr' hlr
  have hBrh : B r ≤ B h := mono hr' hh' hrh
  have hBh0 : 0 < B h := by linarith
  have hBhr : B h ≤ q * B r := scale_far hR hr' (by linarith)
  -- the ends
  set u := M ^ ν' with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow hM hν'0.le
  have huk : u ^ k = q := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hM0, hq, Real.sqrt_eq_rpow]
    congr 1; rw [hν']; field_simp
  have hJh : J * u ^ k ≤ h := by
    rw [huk, hh, mul_comm]
    exact mul_le_mul_of_nonneg_left hrJ (by linarith)
  have bLow := ends S X h (B h) u e z₁ hu1 hJh (hBs.2 h hh').1 he
  have hH0 : 0 ≤ (m : ℝ) * l := by positivity
  have bUp := ends S X h (B h) u (e + h + m * l) z₂ hu1 hJh (hBs.2 h hh').1 (by linarith)
  -- the line
  set y : ℕ → ℝ := fun i => z₂ + (i : ℝ) / m * (z₁ - z₂) with hy
  have hm0 : 0 < (m : ℝ) := lt_of_lt_of_le (by positivity) hm1
  have hx₀ : |z₂ - (⌊z₂⌋ : ℤ)| ≤ 1 := by
    rw [abs_of_nonneg (by linarith [Int.floor_le z₂])]
    linarith [Int.lt_floor_add_one z₂]
  have hstart : |y 0 - (⌊z₂⌋ : ℤ)| / B l ^ 2 ≤ c * m / 4 := by
    have e0 : y 0 = z₂ := by simp [hy]
    have p1 : 1 ≤ c * m / 4 := by
      rw [div_le_iff₀ hc] at hK4
      have : K ≤ m := le_trans (le_mul_of_one_le_right hK0.le hM) hm1
      nlinarith
    rw [e0]
    exact (div_le_self (abs_nonneg _) (one_le_pow₀ hBl1)).trans (hx₀.trans p1)
  set T := B l / c * (m * L + M) with hT
  have bMid := line_prob X (s := e + h) hc hCs0 hF hl₁ hl0.le (by linarith) (hBs.2 l hl).1 y ⌊z₂⌋
    (fun i _ => line_slow hR hc hD (by linarith) hK1 rate hl hlr hrl hm1 hz i) hstart (B h ^ 2) T
  have hym : y m = z₁ := by
    simp only [hy]; rw [div_self hm0.ne']; ring
  rw [hym] at bMid
  set Mid := {ω | ¬ ∃ w : ℤ, |z₁ - w| < B h ^ 2 ∧ Linked X (e + h) (m * l) ⌊z₂⌋ w T ω} with hMid
  -- the cost
  have hcost : 2 * (J * B h * u ^ k) + T + 1 ≤ C * M * B r := by
    rw [huk]
    exact far_cost hc hL0 hK0.le (by linarith) hBl.le hBr1 hBlr hBhr hqq (by linarith) hM hm2
      ((le_max_right _ _).trans (le_max_left _ _))
  -- off the bad events the bins are joined
  have hend : e + M * r = e + h + m * l + h := by rw [hml]; ring
  have hsub : (joinsBins X e (e + M * r) (B r) (C * M * B r) z₁ z₂)ᶜ ⊆
      {ω | ¬ regular (X.N ω)} ∪ (joinsNear X e h (B h) 1 (J * B h * u ^ k) z₁)ᶜ ∪
        (joinsNear X (e + h + m * l) h (B h) 1 (J * B h * u ^ k) z₂)ᶜ ∪ Mid := by
    intro ω hω
    by_contra good
    simp only [mem_union, not_or, mem_compl_iff, not_not, hMid, mem_ofPred_eq] at good
    obtain ⟨⟨⟨g0, g1⟩, g2⟩, g3⟩ := good
    refine hω fun x y hx hy => ?_
    have j := bins_of_good X g0 he hh0 hH0 hBr1 hBrh (by rw [abs_sub_comm]; exact hx₀) g1 g2 g3
      x y hx hy
    rw [hend]
    intro w w1 w2
    obtain ⟨p, V, h3, h4⟩ := j w w1 w2
    exact ⟨p, V, h3, h4.trans hcost⟩
  -- the probabilities
  have hMν : c₀ * M ^ ν ≤ M ^ ν :=
    mul_le_of_le_one_left (Real.rpow_nonneg hM0 _) (min_le_left _ _)
  set E := exp (-(c₀ * M ^ ν)) with hE
  have hexp : exp (-u) ≤ E := by
    apply Real.exp_le_exp.2
    have := Real.rpow_le_rpow_of_exponent_le hM (min_le_left ν' a)
    linarith
  have hexpM : exp (-M) ≤ E := by
    apply Real.exp_le_exp.2
    have : M ^ ν ≤ M := by
      simpa using Real.rpow_le_rpow_of_exponent_le hM (by linarith : ν ≤ 1)
    linarith
  have hfar : exp (-(lam * (B h ^ 2 / B l ^ 2))) ≤ E :=
    Real.exp_le_exp.2 (neg_le_neg (far_tail hR hlam0 hl hl0 hlr hM (by linarith)
      (min_le_right _ _) (min_le_right _ _)))
  have hMidR : X.law.real Mid ≤ (Kf + 1) * E := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (bMid.trans ?_)
    have t2 : ENNReal.ofReal Cs ^ m * ENNReal.ofReal (exp (-(c / B l * T))) ≤
        ENNReal.ofReal E := (cost_tail hBl hc m).trans (ENNReal.ofReal_le_ofReal hexpM)
    have t1 : followK c Cs * ENNReal.ofReal (exp (-(lam * (B h ^ 2 / B l ^ 2)))) ≤
        ENNReal.ofReal (Kf * E) := by
      rw [ENNReal.ofReal_mul hKf0, hKf, ENNReal.ofReal_toReal (followK_ne_top hc hCs0)]
      gcongr
    rw [add_mul, one_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add t1 t2
  have hreg : X.law.real {ω | ¬ regular (X.N ω)} = 0 := by
    rw [measureReal_def, ae_iff.1 (regular_ae X.clocks.1), ENNReal.toReal_zero]
  have hJE : J * exp (-u) ≤ J * E := mul_le_mul_of_nonneg_left hexp (by linarith)
  calc X.law.real _ ≤ _ := measureReal_mono hsub
    _ ≤ 0 + J * E + J * E + (Kf + 1) * E := by
        refine (measureReal_union_le _ _).trans (add_le_add ?_ hMidR)
        refine (measureReal_union_le _ _).trans (add_le_add ?_ (bUp.trans hJE))
        exact (measureReal_union_le _ _).trans (add_le_add hreg.le (bLow.trans hJE))
    _ = Cp * E := by rw [hCp]; ring
    _ ≤ C * E := mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_left _ _)) (Real.exp_pos _).le

/-- **The unit C4.** -/
theorem joinsSupply : JoinsSupply.{v} := fun hs hr hd =>
  ⟨uniformSteering hd, uniformJoins hs hr hd, uniformLongJoins hs hr hd⟩

end TetrominoDeposition.Mix.Joins
