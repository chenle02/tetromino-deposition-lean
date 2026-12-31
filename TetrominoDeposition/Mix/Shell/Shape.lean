/-
Le Chen. L:mix-shell, what the windows need from the ratios and from E:mix-54. The scale is
monotone and grows at least like a power, from the first age on. The shape Φ is subadditive
and superlinear in the distance, and a far site costs at least a multiple of its distance over
the scale. The last constant depends on the cutoff age only. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.ShellTarget
import TetrominoDeposition.Speed.RandomSlopeZero
import TetrominoDeposition.Speed.StrictClauses
import TetrominoDeposition.Speed.StrictSpeedClosure
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix.Shell

open Ages (Diagram)
open Shells.Dual (phi)
open Shells.Variables (kappa)

universe v

section Shape

variable {S : Type*} [MeasurableSpace S] (X : Diagram S)

lemma kappa_zero : kappa X.speed 0 = 0 := by simp [Shells.Variables.kappa]

lemma kappa_even (p : ℝ) : kappa X.speed (-p) = kappa X.speed p := by
  simp only [Shells.Variables.kappa, Speed.speed_even X p]

lemma kappa_abs (p : ℝ) : kappa X.speed |p| = kappa X.speed p := by
  rcases abs_choice p with h | h <;> rw [h]
  exact kappa_even X p

lemma kappa_nonneg (p : ℝ) : 0 ≤ kappa X.speed p := by
  rcases eq_or_ne p 0 with rfl | hp
  · exact (kappa_zero X).ge
  · rw [← kappa_abs]
    exact sub_nonneg.2 (Speed.speed_gain X (abs_pos.2 hp)).le

lemma shape_bdd (lam x : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    BddAbove ((fun p => p * x - h * kappa X.speed p) '' Icc (-lam) lam) := by
  refine ⟨lam * |x|, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  have h1 := mul_nonneg hh (kappa_nonneg X p)
  have h2 : p * x ≤ lam * |x| := (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.2 hp) (abs_nonneg _))
  dsimp only
  linarith

lemma le_shape {lam h p : ℝ} (x : ℝ) (hh : 0 ≤ h) (hp : |p| ≤ lam) :
    p * x - h * kappa X.speed p ≤ costShape X lam h x :=
  le_csSup (shape_bdd X lam x hh) ⟨p, abs_le.1 hp, rfl⟩

lemma shape_le {lam h x K : ℝ} (hl : 0 ≤ lam)
    (H : ∀ p, |p| ≤ lam → p * x - h * kappa X.speed p ≤ K) : costShape X lam h x ≤ K := by
  refine csSup_le (Set.Nonempty.image _ ⟨0, by constructor <;> linarith⟩) ?_
  rintro _ ⟨p, hp, rfl⟩
  exact H p (abs_le.2 hp)

/-- Φ is subadditive. -/
lemma shape_add {lam h t x y : ℝ} (hl : 0 ≤ lam) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    costShape X lam (h + t) (x + y) ≤ costShape X lam h x + costShape X lam t y := by
  refine shape_le X hl fun p hp => ?_
  have h1 := le_shape X x hh hp
  have h2 := le_shape X y ht hp
  linarith

/-- Φ grows at least linearly in the distance. For c = 1 it is monotone and even. -/
lemma shape_super {lam h x y c : ℝ} (hl : 0 ≤ lam) (hh : 0 ≤ h) (hc : 1 ≤ c)
    (hxy : c * |x| ≤ |y|) : c * costShape X lam h x ≤ costShape X lam h y := by
  have hc' : 0 < c := by linarith
  rw [← le_div_iff₀' hc']
  refine shape_le X hl fun p hp => (le_div_iff₀' hc').2 ?_
  obtain ⟨q, hq, hy⟩ : ∃ q, |q| = |p| ∧ q * y = |p| * |y| := by
    rcases le_total 0 y with h | h
    · exact ⟨|p|, abs_abs p, by rw [abs_of_nonneg h]⟩
    · exact ⟨-|p|, by rw [abs_neg, abs_abs], by rw [abs_of_nonpos h]; ring⟩
  have h1 := le_shape X y hh (hq.trans_le hp)
  rw [hy, ← kappa_abs X q, hq, kappa_abs] at h1
  have h2 : p * x ≤ |p| * |x| := (le_abs_self _).trans (abs_mul _ _).le
  have h3 := mul_le_mul_of_nonneg_left hxy (abs_nonneg p)
  have h4 := mul_nonneg hh (kappa_nonneg X p)
  nlinarith [mul_le_mul_of_nonneg_left h2 hc'.le, mul_le_mul_of_nonneg_right hc h4]

lemma shape_mono {lam h x y : ℝ} (hl : 0 ≤ lam) (hh : 0 ≤ h) (hxy : |x| ≤ |y|) :
    costShape X lam h x ≤ costShape X lam h y := by
  simpa using shape_super X hl hh le_rfl (by simpa using hxy)

lemma shape_neg {lam h x : ℝ} (hl : 0 ≤ lam) (hh : 0 ≤ h) :
    costShape X lam h (-x) = costShape X lam h x :=
  (shape_mono X hl hh (abs_neg x).le).antisymm (shape_mono X hl hh (abs_neg x).ge)

lemma shape_nonneg {lam h : ℝ} (x : ℝ) (hl : 0 ≤ lam) (hh : 0 ≤ h) :
    0 ≤ costShape X lam h x := by
  simpa [kappa_zero] using le_shape X (p := 0) x hh (by simpa using hl)

lemma shape_anti {lam h t : ℝ} (x : ℝ) (hl : 0 ≤ lam) (hh : 0 ≤ h) (hht : h ≤ t) :
    costShape X lam t x ≤ costShape X lam h x := by
  refine shape_le X hl fun p hp => ?_
  have h1 := le_shape X x hh hp
  have h2 := mul_le_mul_of_nonneg_right hht (kappa_nonneg X p)
  linarith

/-- Φ is homogeneous. -/
theorem shape_scale (lam x : ℝ) {h : ℝ} (hh : 0 < h) :
    costShape X lam h x = h * costShape X lam 1 (x / h) := by
  unfold costShape
  rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg hh.le, ← image_smul, image_image]
  congr 1
  refine image_congr fun p _ => ?_
  simp only [smul_eq_mul]
  field_simp

/-- A larger age has a larger scale. -/
lemma scale_mono {s t a b : ℝ} (hs : 0 < s) (hst : s ≤ t) (ha : IsScale X s a)
    (hb : IsScale X t b) : a ≤ b := by
  by_contra hab
  rw [not_le] at hab
  have b0 : 0 < b := zero_lt_one.trans_le hb.1
  have a0 : 0 < a := b0.trans hab
  have h := (Speed.speed_convex X).2 (mem_univ (1 / b)) (mem_univ 0) (div_nonneg b0.le a0.le)
    (sub_nonneg.2 ((div_le_one a0).2 hab.le)) (add_sub_cancel _ _)
  simp only [smul_eq_mul, mul_zero, add_zero] at h
  rw [show b / a * (1 / b) = 1 / a by field_simp] at h
  have h1 : X.speed (1 / a) - X.speed 0 ≤ b / a * (X.speed (1 / b) - X.speed 0) := by linarith
  have ea : X.speed (1 / a) - X.speed 0 = a / s := (eq_div_iff hs.ne').2 (by linarith [ha.2])
  have eb : X.speed (1 / b) - X.speed 0 = b / t :=
    (eq_div_iff (hs.trans_le hst).ne').2 (by linarith [hb.2])
  rw [ea, eb, div_mul_div_comm, div_le_div_iff₀ hs (mul_pos a0 (hs.trans_le hst))] at h1
  have h2 : b * b * s < a * a * s := by gcongr
  have h3 : a * a * s ≤ a * a * t := by gcongr
  nlinarith

end Shape

/-- The scale from the first age on: at least one, monotone, and growing like a power. -/
structure Grows (A : ℝ → ℝ) (t₀ a K : ℝ) : Prop where
  first : 1 ≤ t₀
  exponent : 0 < a
  const : 1 ≤ K
  one : ∀ s, t₀ ≤ s → 1 ≤ A s
  mono : MonotoneOn A (Ici t₀)
  power : ∀ s t, t₀ ≤ s → s ≤ t → (t / s) ^ a * A s ≤ K * A t

/-- The growth holds from any first age, with constants common to all fractions. -/
theorem uniform_grows (hr : UniformPowerRatio.{v}) : ∃ a : ℝ, 0 < a ∧ ∀ t₀ : ℝ, 1 ≤ t₀ →
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (A : ℝ → ℝ),
      ScaleFrom X t₀ A → Grows A t₀ a K := by
  obtain ⟨a, _, R, t₁, ha, _, _, hR, ht₁, hr⟩ := hr
  have p1 : 1 ≤ t₁ ^ a := Real.one_le_rpow ht₁ ha.le
  refine ⟨a, ha, fun t₀ h0 => ⟨R * t₁ ^ a, one_le_mul_of_one_le_of_one_le hR p1,
    fun S _ X A hA => ?_⟩⟩
  have mono : MonotoneOn A (Ici t₀) := fun s hs t ht hst =>
    scale_mono X (by linarith [mem_Ici.1 hs]) hst (hA s hs) (hA t ht)
  refine ⟨h0, ha, one_le_mul_of_one_le_of_one_le hR p1, fun s hs => (hA s hs).1, mono,
    fun s t hs hst => ?_⟩
  have s0 : 0 < s := by linarith
  have t0 : 0 < t := by linarith
  have As : 0 < A s := by linarith [(hA s hs).1]
  have At : 0 < A t := by linarith [(hA t (hs.trans hst)).1]
  have m1 := mono hs (hs.trans hst) hst
  have R0 : 0 ≤ R := by linarith
  -- the ratio from an age at which the input holds
  have key {s : ℝ} (h1 : t₀ ≤ s) (h2 : t₁ ≤ s) (h3 : s ≤ t) : (t / s) ^ a * A s ≤ R * A t := by
    have h := (hr S X s t _ _ h2 h3 (hA s h1) (hA t (h1.trans h3))).1
    have := (hA s h1).1
    rw [div_le_div_iff₀ (by linarith) (by linarith)] at h
    linarith
  rcases le_total t₁ s with h1 | h1
  · refine (key hs h1 hst).trans ?_
    calc R * A t = R * 1 * A t := by ring
      _ ≤ _ := by gcongr
  rcases le_total t₁ t with h2 | h2
  · have h3 := key (hs.trans h1) le_rfl h2
    have h4 := mono hs (hs.trans h1) h1
    have h5 : (t / s) ^ a ≤ (t / t₁) ^ a * t₁ ^ a := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ ha.le
      rw [div_mul_cancel₀ _ (by positivity)]
      exact div_le_self t0.le (h0.trans hs)
    calc (t / s) ^ a * A s ≤ (t / t₁) ^ a * t₁ ^ a * A t₁ := by gcongr
      _ = (t / t₁) ^ a * A t₁ * t₁ ^ a := by ring
      _ ≤ R * A t * t₁ ^ a := by gcongr
      _ = _ := by ring
  · have h5 : (t / s) ^ a ≤ t₁ ^ a :=
      Real.rpow_le_rpow (by positivity) ((div_le_self t0.le (h0.trans hs)).trans h2) ha.le
    calc (t / s) ^ a * A s ≤ t₁ ^ a * A t := by gcongr
      _ = 1 * t₁ ^ a * A t := by ring
      _ ≤ _ := by gcongr

/-- What the windows use of the shape at the slope lam: the slope is not negative, the shape is the
cost of L:mix-cost, and a site at the distance x from the start costs at least c |x| / A. -/
structure Priced {S : Type*} [MeasurableSpace S] (X : Diagram S) (A : ℝ → ℝ)
    (t₀ qs lam c R : ℝ) : Prop where
  slope : 0 ≤ lam
  speed : qs ≤ 1
  cut : ∀ h x : ℝ, 0 < h → costShape X lam h x = h * cutDual X qs lam (x / h)
  phi : ∀ h x : ℝ, 0 < h → |x| ≤ qs * h → costShape X lam h x = h * phi X.speed (x / h)
  gain : ∀ h x : ℝ, 0 < h → R * A (max h t₀) ^ 2 ≤ |x| →
    c * |x| ≤ costShape X lam h x * A (max h t₀)

/-- E:mix-54 and the ratios give these facts, with constants that depend on the cutoff age. -/
theorem uniform_price (hs : UniformScale.{v}) (hr : UniformPowerRatio.{v})
    (hl : UniformSupportLines.{v}) : ∃ t₂ : ℝ, ∀ t₀ rs : ℝ, 1 ≤ t₀ → t₀ ≤ rs → t₂ ≤ rs →
      ∃ c R : ℝ, 0 < c ∧ 1 ≤ R ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S)
        (A : ℝ → ℝ), ScaleFrom X t₀ A → ∀ lam : ℝ, Supports X (A rs ^ 2 / rs) lam →
          Priced X A t₀ (A rs ^ 2 / rs) lam c R := by
  obtain ⟨_, _, s₀, _, _, -, hs⟩ := hs
  obtain ⟨_, b, R, t₁, _, _, hb, hR, ht₁, hr⟩ := hr
  obtain ⟨B₀, C, t₂, _, hB₀, hC, ht₂, -, hl⟩ := hl
  have hb' : 0 < 1 - 2 * b := by linarith
  set g := 2 * B₀ * R ^ 2 with hg
  have g1 : 1 ≤ g := by nlinarith [one_le_pow₀ (n := 2) hR]
  set ρ := g ^ (1 / (1 - 2 * b)) with hρ
  have ρ1 : 1 ≤ ρ := Real.one_le_rpow g1 (by positivity)
  refine ⟨max t₂ (max s₀ t₁), fun t₀ rs h0 h1 h2 => ?_⟩
  have r1 : t₂ ≤ rs := (le_max_left _ _).trans h2
  have r2 : s₀ ≤ rs := (le_max_left _ _).trans ((le_max_right _ _).trans h2)
  have r3 : t₁ ≤ rs := (le_max_right _ _).trans ((le_max_right _ _).trans h2)
  have rs0 : 0 < rs := by linarith
  set h₀ := ρ * rs with hh₀
  have hrs : rs ≤ h₀ := le_mul_of_one_le_left rs0.le ρ1
  have h₀1 : 1 ≤ h₀ := (h0.trans h1).trans hrs
  have C0 : 0 < C := by linarith
  refine ⟨1 / (C * h₀), h₀ ^ 2, by positivity, one_le_pow₀ h₀1, fun S _ X A hA lam hlam => ?_⟩
  have hB := hA rs h1
  have B1 : 1 ≤ A rs := hB.1
  have root {s : ℝ} (h3 : rs ≤ s) : A s ^ 2 ≤ s := by
    have h4 := ((hs S X s (r2.trans h3)).2 _ (hA s (h1.trans h3))).2
    exact (Real.le_sqrt (by linarith [(hA s (h1.trans h3)).1]) (by linarith)).1 h4
  obtain ⟨⟨l0, -⟩, shape, beyond, -, -, -, -, -, last⟩ := hl S X rs (A rs) lam r1 hB hlam
  set Q := A rs ^ 2 / rs with hQ
  have Q0 : 0 < Q := by positivity
  refine ⟨l0.le, (div_le_one rs0).2 (root le_rfl), fun h x hh => ?_,
    fun h x hh hx => (shape h x hh hx).2, fun h x hh hx => ?_⟩
  · rw [shape_scale X lam x hh, cutDual]
    split_ifs with hq
    · rw [(shape 1 (x / h) one_pos (by rwa [mul_one])).2, one_mul, div_one]
    · rw [beyond _ (not_le.1 hq).le]
      rfl
  -- the velocity of a late age is small against Q
  have late {s : ℝ} (h3 : h₀ ≤ s) : B₀ * (A s ^ 2 / s) < Q := by
    have h4 : rs ≤ s := hrs.trans h3
    have s0 : 0 < s := rs0.trans_le h4
    set u := s / rs with hu
    have u0 : 0 < u := by positivity
    have hρu : ρ ≤ u := (le_div_iff₀ rs0).2 h3
    have k1 : A s ≤ R * u ^ b * A rs := (div_le_iff₀ (by linarith)).1
      (hr S X rs s _ _ r3 h4 hB (hA s (h1.trans h4))).2.1
    have k2 := pow_le_pow_left₀ (by linarith [(hA s (h1.trans h4)).1]) k1 2
    have k3 : g ≤ u ^ (1 - 2 * b) := by
      calc g = ρ ^ (1 - 2 * b) := by
            rw [hρ, ← Real.rpow_mul (by linarith), one_div, inv_mul_cancel₀ hb'.ne', Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow (by linarith) hρu hb'.le
    have k4 : u ^ (1 - 2 * b) * (u ^ b) ^ 2 = u := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul u0.le, ← Real.rpow_add u0]
      norm_num
      ring_nf
      exact Real.rpow_one u
    have k5 : 2 * B₀ * A s ^ 2 ≤ Q * s := by
      calc 2 * B₀ * A s ^ 2 ≤ 2 * B₀ * (R * u ^ b * A rs) ^ 2 :=
            mul_le_mul_of_nonneg_left k2 (by linarith)
        _ = g * (u ^ b) ^ 2 * A rs ^ 2 := by rw [hg]; ring
        _ ≤ u ^ (1 - 2 * b) * (u ^ b) ^ 2 * A rs ^ 2 := by gcongr
        _ = Q * s := by rw [k4, hu, hQ]; field_simp
    have : B₀ * (A s ^ 2 / s) ≤ Q / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ s0]
      linarith
    linarith
  -- compare with the age h₀
  have m1 : t₀ ≤ max h h₀ := (h1.trans hrs).trans (le_max_right _ _)
  set s := max h h₀
  set a := A (max h t₀) with ha
  have a1 : 1 ≤ a := (hA _ (le_max_right _ _)).1
  have as1 : 1 ≤ A s := (hA s m1).1
  have hAs : A s ≤ h₀ * a := by
    rcases le_total h₀ h with h3 | h3
    · have : a = A s := by
        rw [ha, max_eq_left ((h1.trans hrs).trans h3), show s = h from max_eq_left h3]
      rw [this]
      exact le_mul_of_one_le_left (by linarith) h₀1
    · have h4 : s = h₀ := max_eq_right h3
      have h5 := root hrs
      rw [h4]
      have h6 : A h₀ ≤ A h₀ ^ 2 := le_self_pow₀ (by rwa [h4] at as1) two_ne_zero
      exact (h6.trans h5).trans (le_mul_of_one_le_right (by linarith) a1)
  have h7 : A s ^ 2 ≤ |x| := by
    refine le_trans ?_ hx
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) hAs 2
  have low := (last s (A s) (r1.trans (hrs.trans (le_max_right _ _))) (hA s m1)
    (late (le_max_right _ _)) x).1 h7
  have h8 := shape_anti X x l0.le hh.le (le_max_left h h₀)
  have h9 := shape_nonneg X x l0.le hh.le
  have as0 : 0 < A s := by linarith
  have h10 : |x| ≤ C * costShape X lam h x * A s := by
    rw [show A s * (|x| / A s ^ 2) = |x| / A s by field_simp, div_le_iff₀ as0] at low
    exact low.trans (by gcongr)
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  calc |x| ≤ C * costShape X lam h x * A s := h10
    _ ≤ C * costShape X lam h x * (h₀ * a) := by gcongr
    _ = _ := by ring

end TetrominoDeposition.Mix.Shell
