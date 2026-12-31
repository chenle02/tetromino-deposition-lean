/-
Le Chen. T:sh-order. The allowance is at most a constant times the inverse scale, and
the first two bounds of E:sh-variance-3. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.InverseScale.Mean
public import TetrominoDeposition.Cell.FixedSecondClosure
public import TetrominoDeposition.Cell.FixedTailsRescale
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.InverseScale

open Graphical Cell

universe u

/-- Constants of the closing step. The first moment is at most D/(12λ) + RB. -/
structure Rates (C c Co CA M lam eps z A R : ℝ) : Prop where
  lam_pos : 0 < lam
  eps_pos : 0 < eps
  half : eps ≤ 1 / 2
  z_one : 1 ≤ z
  small : 2 * eps * (2 * (1 + 2 * C / c ^ 2) * M) ≤ 1 / (72 * lam)
  far : Real.sqrt (2 * (2 * C * Real.exp (-(c * z)))) ≤
    1 / (288 * lam * (5 + Real.sqrt (1536 * (2 * C)) / c ^ 2) * M)
  A_eq : A = 8 * z * M + 2
  R_eq : R = 36 * lam * Co ^ 2 * A + 2 * CA / eps ^ 3

lemma rates_exist {C c Co CA M lam : ℝ} (hC : 0 < C) (hc : 0 < c) (hM : 0 < M) (hl : 0 < lam) :
    ∃ eps z A R, Rates C c Co CA M lam eps z A R := by
  set b := 2 * (1 + 2 * C / c ^ 2) * M with hb
  have hb0 : 0 ≤ b := by positivity
  set eps := min (1 / 2) (1 / (144 * lam * (b + 1))) with he
  set a := 5 + Real.sqrt (1536 * (2 * C)) / c ^ 2 with ha
  have ha0 : 0 < a := by positivity
  set r := (1 / (288 * lam * a * M)) ^ 2 with hr
  have hr0 : 0 < r := by positivity
  set z := max 1 (4 * C / (c * r)) with hz
  have hz0 : 0 < z := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨eps, z, _, _, hl, lt_min (by norm_num) (by positivity), min_le_left _ _,
    le_max_left _ _, ?_, ?_, rfl, rfl⟩
  · have h := min_le_right (1 / 2 : ℝ) (1 / (144 * lam * (b + 1)))
    rw [← he] at h
    calc 2 * eps * b ≤ 2 * (1 / (144 * lam * (b + 1))) * b :=
          mul_le_mul_of_nonneg_right (by linarith) hb0
      _ = b / (72 * lam * (b + 1)) := by field_simp; ring
      _ ≤ 1 / (72 * lam) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [hl, hb0]
  · rw [Real.sqrt_le_left (by positivity)]
    have h1 := FixedSecond.exp_neg_le_inv (show 0 < c * z by positivity)
    have h2 : 4 * C / (c * r) ≤ z := le_max_right _ _
    calc 2 * (2 * C * Real.exp (-(c * z))) ≤ 2 * (2 * C * (1 / (c * z))) := by gcongr
      _ = 4 * C / (c * z) := by ring
      _ ≤ r := by
          rw [div_le_iff₀ (by positivity)]
          rw [div_le_iff₀ (by positivity)] at h2
          nlinarith only [h2]

/-- The arithmetic of the closing step for one duration. -/
lemma first_moment_arith {C c Co CA M lam eps z A R D B X F E : ℝ} {m : ℕ}
    (h : Rates C c Co CA M lam eps z A R) (hC : 0 < C) (hc : 0 < c) (hCo : 0 < Co)
    (hM : 0 < M) (hB : 1 ≤ B) (hBD : B ≤ D) (hm : (m : ℝ) ≤ 2 * (A * D * B))
    (hX : X ≤ F + E)
    (hF : F ≤ Co * Real.sqrt m + 2 * (4 * (5 + Real.sqrt (1536 * (2 * C)) / c ^ 2) * (M * D)) *
      Real.sqrt (2 * (2 * C * Real.exp (-(c * z)))))
    (hE : E ≤ 2 * (CA * B / eps ^ 3 + eps * (2 * (1 + 2 * C / c ^ 2) * (M * D)))) :
    X ≤ D / (12 * lam) + R * B := by
  have hl := h.lam_pos
  have he := h.eps_pos
  have hz := h.z_one
  have hA0 : 0 < A := by rw [h.A_eq]; positivity
  have hB0 : 0 < B := by linarith
  have hD0 : 0 < D := by linarith
  set a := 5 + Real.sqrt (1536 * (2 * C)) / c ^ 2 with ha
  have ha0 : 0 < a := by positivity
  have h₁ : Co * Real.sqrt m ≤ D / (72 * lam) + 36 * lam * Co ^ 2 * A * B := by
    have e : Co * Real.sqrt m = Real.sqrt (Co ^ 2 * m) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hCo.le]
    rw [e, Real.sqrt_le_left (by positivity)]
    have huv : D / (72 * lam) * (36 * lam * Co ^ 2 * A * B) = Co ^ 2 * A * D * B / 2 := by
      field_simp; ring
    have hh : Co ^ 2 * (m : ℝ) ≤ Co ^ 2 * (2 * (A * D * B)) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    nlinarith only [sq_nonneg (D / (72 * lam) - 36 * lam * Co ^ 2 * A * B), huv, hh]
  have h₂ : 2 * (4 * a * (M * D)) * Real.sqrt (2 * (2 * C * Real.exp (-(c * z)))) ≤
      D / (36 * lam) := by
    calc _ ≤ 2 * (4 * a * (M * D)) * (1 / (288 * lam * a * M)) :=
          mul_le_mul_of_nonneg_left h.far (by positivity)
      _ = D / (36 * lam) := by field_simp; ring
  have h₃ : 2 * (eps * (2 * (1 + 2 * C / c ^ 2) * (M * D))) ≤ D / (72 * lam) := by
    have := mul_le_mul_of_nonneg_right h.small hD0.le
    calc _ = 2 * eps * (2 * (1 + 2 * C / c ^ 2) * M) * D := by ring
      _ ≤ 1 / (72 * lam) * D := this
      _ = D / (72 * lam) := by ring
  have h₄ : R * B = 36 * lam * Co ^ 2 * A * B + 2 * (CA * B / eps ^ 3) := by
    rw [h.R_eq]; ring
  have h₅ : D / (72 * lam) + D / (36 * lam) + D / (72 * lam) ≤ D / (12 * lam) := by
    have e : D / (72 * lam) + D / (36 * lam) + D / (72 * lam) = D / (18 * lam) := by
      field_simp; ring
    rw [e]
    exact div_le_div_of_nonneg_left hD0.le (by positivity) (by linarith only [hl])
  linarith only [hX, hF, hE, h₁, h₂, h₃, h₄, h₅]

/-- **D is at most a constant times B**, with the tails at height MD. The constants precede the
clocks and the duration. -/
theorem allow_le (hI : Scales.Inputs.{u}) (hQ : Scales.FlatPathTest.{u}) {g : ℝ → ℝ}
    {L : Time → ℝ} {ν : Measure (Profile ℝ)} (hS : Speed.{u} g) (hm : Scales.Model.{u} g L ν)
    {c₀ : ℝ} {C₀ : ℝ → ℝ} (hC₀ : ∀ q, 1 ≤ q → 0 < C₀ q) (hV : AnchorFlatMoments.{u} C₀)
    (hV' : AnchorProfileMoments.{u} c₀ C₀) :
    ∃ M C c K : ℝ, 2 ≤ M ∧ 0 < C ∧ 0 < c ∧ 1 ≤ K ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N → ∀ (t : Time) (B : ℝ), 1 ≤ t → 1 ≤ B →
          (t : ℝ) * (g (1 / B) - g 0) = B →
          Scales.Tails.{u} (g 0) t (M * allow P N (g 0) B t) (1 / B) C c ∧
            allow P N (g 0) B t ≤ K * B := by
  have hL := hI.1
  have hLaw := hL.2.2.2.2.1
  have hMom := hL.2.2.2.1
  have hν := hm.attains.1
  obtain ⟨η, A₀, C, c, hη, -, hC, hc, hQ'⟩ := hQ hI g L ν hm
  obtain ⟨M, hM, htest⟩ := tests_hold hL hS hC₀ hV hη.1
  obtain ⟨Co, hCo, hosc⟩ := flat_osc hC₀ hV hLaw (q := 1) le_rfl
  obtain ⟨CA, hCA, hpen⟩ := FixedSecond.penalized_mean (fun p => C₀ p ^ (p : ℝ))
  have hM0 : 0 < M := by linarith
  set Q := 2 * (1 + 40320 * (2 * C) / c ^ 8) * M ^ 4 with hQdef
  have hQ0 : 0 ≤ Q := by positivity
  set lam := 12 * Q + 1 with hlam
  have hl : 0 < lam := by positivity
  have hQl : Q / lam ^ 2 ≤ 1 / 12 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith only [hQ0, hlam]
  obtain ⟨eps, z, A, R, hR⟩ := rates_exist (Co := Co) (CA := CA) hC hc hM0 hl
  have he := hR.eps_pos
  have hz := hR.z_one
  have hA0 : 0 < A := by rw [hR.A_eq]; positivity
  have hR0 : 0 ≤ R := by rw [hR.R_eq]; positivity
  refine ⟨M, C, c, max 2 (12 * lam * R), hM, hC, hc, one_le_two.trans (le_max_left _ _), ?_⟩
  intro Ω _ P _ N h t B ht hB hroot
  have ht0 : (0 : Time) < t := zero_lt_one.trans_le ht
  have hB0 : 0 < B := by linarith
  set D := allow P N (g 0) B t with hD
  have hBD : B ≤ D := le_allow _ _ _ _ _
  have hD0 : 0 < D := by linarith
  have hK : 0 < M * D := by positivity
  have hl0 : 0 < 1 / B := by positivity
  have hv : 0 ≤ g 0 := by linarith [hm.speed]
  have hT : Scales.Tails.{u} (g 0) t (M * D) (1 / B) C c :=
    (hQ' t ht (M * D) (by nlinarith) (1 / B) ⟨hl0, by rw [div_le_one hB0]; exact hB⟩
      (htest Ω P N h t B ht0 hB hroot)).1
  refine ⟨hT, ?_⟩
  obtain ⟨hbdd, hΦi, hΦ⟩ := hpen ν hm.attains.2.1
    (profile_moments hC₀ hV' hm.attains hm.past) B eps hB he (by linarith [hR.half])
  -- the first moment at every duration
  have hE1 : ∀ s : Time, s ≤ t →
      ∫ ω, |flat (N ω) s 0 - s * g 0| ∂P ≤ D / (12 * lam) + R * B := by
    intro s hst
    have iF := flat_int hMom h s
    rcases (show (0 : Time) ≤ s from bot_le).eq_or_lt with rfl | hs
    · have : ∫ ω, |flat (N ω) 0 0 - ((0 : Time) : ℝ) * g 0| ∂P = 0 := by
        rw [integral_congr_ae (g := fun _ => (0 : ℝ))]
        · simp
        · filter_upwards [good_ae h] with ω hn
          rw [flat_start hn, NNReal.coe_zero, zero_mul, sub_zero, abs_zero]
      rw [this]
      positivity
    set m := ⌈A * D * B⌉₊ with hmdef
    have hDB : 1 ≤ D * B := one_le_mul_of_one_le_of_one_le (hB.trans hBD) hB
    have hA2 : 2 ≤ A := by
      have : 0 ≤ 8 * z * M := by positivity
      rw [hR.A_eq]; linarith only [this]
    have hADB : 2 ≤ A * D * B := by
      have := mul_le_mul hA2 hDB (by norm_num) hA0.le
      rw [mul_assoc]; linarith only [this]
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by linarith only [hADB])).ne'
    have hmle : (m : ℝ) ≤ 2 * (A * D * B) := by
      have := Nat.ceil_lt_add_one (show 0 ≤ A * D * B by linarith only [hADB])
      linarith only [this, hADB]
    have hzm : 4 * (z * (M * D)) / (1 / B) ≤ ((m : ℝ) - 1) / 2 := by
      rw [div_div_eq_mul_div, div_one, le_div_iff₀ (by norm_num)]
      have h₁ : A * D * B ≤ m := Nat.le_ceil _
      have h₂ : A * D * B = 8 * z * M * (D * B) + 2 * (D * B) := by rw [hR.A_eq]; ring
      nlinarith only [h₁, h₂, hDB]
    have hdev := mean_deviation hLaw h hv hT hst hK hl0 hC.le hc hm1 hz hzm iF
      (hosc Ω P N h s hs m hm1 0)
    have hcrest := mean_of_tail (crest_int hS h s (1 / B)) hK hc hC.le (fun z hz =>
      crest_tail hLaw h hv hT hst hz hK.le hl0)
    have hdef := mean_defect hS h hm.attains.2.1 hm.gain s iF he.le hR.half hbdd hΦi hΦ hcrest
    refine first_moment_arith hR hC hc hCo hM0 hB hBD hmle ?_ hdev hdef
    have hlow := flat_mean hS h s
    have i1 : Integrable (fun ω => |flat (N ω) s 0 - ∫ w, flat (N w) s 0 ∂P|) P :=
      (iF.sub (integrable_const _)).abs
    have : ∫ ω, |flat (N ω) s 0 - s * g 0| ∂P ≤ ∫ ω, (|flat (N ω) s 0 -
        ∫ w, flat (N w) s 0 ∂P| + (s * g 0 - ∫ w, flat (N w) s 0 ∂P)) ∂P :=
      integral_mono (iF.sub (integrable_const _)).abs (i1.add (integrable_const _)) (fun ω => by
        have := abs_sub_le (flat (N ω) s 0) (∫ w, flat (N w) s 0 ∂P) (s * g 0)
        rw [abs_sub_comm (∫ w, flat (N w) s 0 ∂P) (s * g 0),
          abs_of_nonneg (sub_nonneg.2 hlow)] at this
        exact this)
    rwa [integral_add i1 (integrable_const _), integral_const, probReal_univ, one_smul] at this
  have hE4 : ∀ s : Time, s ≤ t → Integrable (fun ω => (flat (N ω) s 0 - s * g 0) ^ 4) P ∧
      ∫ ω, (flat (N ω) s 0 - s * g 0) ^ 4 ∂P ≤ Q * D ^ 4 := by
    intro s hst
    have hX : AEMeasurable (fun ω => flat (N ω) s 0 - s * g 0) P :=
      ((flat_int hMom h s).sub (integrable_const _)).aestronglyMeasurable.aemeasurable
    obtain ⟨i4, h4⟩ := FixedSecond.fourth_moment hX hK (show 0 ≤ 2 * C by positivity) hc
      fun z hz => point_tail hLaw h hv hT hst hz hK.le hl0 0
    refine ⟨i4, h4.trans (le_of_eq ?_)⟩
    rw [hQdef]; ring
  by_contra hcase'
  have hcase : max 2 (12 * lam * R) * B < D := lt_of_not_ge hcase'
  have hhalf : ∀ s : Iic t, dev P N (g 0) s ≤ D / 2 := by
    rintro ⟨s, hs⟩
    obtain ⟨i4, h4⟩ := hE4 s hs
    exact FixedSecond.l2_half (dev_mem hMom h (g 0) s) i4 hD0 hB0.le hl hR0 h4 hQl (hE1 s hs)
      (le_max_right _ _) hcase
  have hsup : D - B ≤ D / 2 := by
    have : D - B = ⨆ s : Iic t, dev P N (g 0) s := by
      rw [hD, allow, add_sub_cancel_left]
    rw [this]
    have : Nonempty (Iic t) := ⟨⟨0, (bot_le : (0 : Time) ≤ t)⟩⟩
    exact ciSup_le hhalf
  have h2 : 2 * B ≤ max 2 (12 * lam * R) * B :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hB0.le
  linarith only [hsup, hcase, h2]

/-- **The first two bounds of E:sh-variance-3**, for every solution b of the inverse equation. -/
theorem inverse_tails (hI : Scales.Inputs.{u}) (hQ : Scales.FlatPathTest.{u}) {g b : ℝ → ℝ}
    {L : Time → ℝ} {ν : Measure (Profile ℝ)} (hS : Speed.{u} g) (hm : Scales.Model.{u} g L ν)
    (hb : AnchorInverse g b) {c₀ : ℝ} {C₀ : ℝ → ℝ} (hC₀ : ∀ q, 1 ≤ q → 0 < C₀ q)
    (hV : AnchorFlatMoments.{u} C₀) (hV' : AnchorProfileMoments.{u} c₀ C₀) :
    ∃ C c t₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < t₀ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N → AnchorInverseTails P N (g 0) b C c t₀ := by
  obtain ⟨M, C, c, K, hM, hC, hc, hK, H⟩ := allow_le hI hQ hS hm hC₀ hV hV'
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 (tendsto_atTop.1 hb.2.2.2.1 1)
  have hLaw := hI.1.2.2.2.2.1
  have hv : 0 ≤ g 0 := by linarith [hm.speed]
  have hW : 0 < M * K := by positivity
  refine ⟨max C (2 * Real.exp c), c / (M * K), max t₁ 1, lt_of_lt_of_le hC (le_max_left _ _),
    by positivity, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro Ω _ P _ N h T hT s hs z hz B
  have hT1 : (1 : ℝ) ≤ T := (le_max_right _ _).trans hT
  have hB : 1 ≤ B := ht₁ T ((le_max_left _ _).trans hT)
  have hB0 : 0 < B := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  obtain ⟨hA, hD⟩ := H Ω P N h T B (by exact_mod_cast hT1) hB (hb.1 T hT0).2.1
  set D := allow P N (g 0) B T with hDdef
  have hBD : B ≤ D := le_allow _ _ _ _ _
  have hH : M * D ≤ M * K * B := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hD (by linarith)
  -- a threshold z B is at least (z/(MK)) M D
  have hth : z / (M * K) * (M * D) ≤ z * B := by
    calc z / (M * K) * (M * D) ≤ z / (M * K) * (M * K * B) :=
          mul_le_mul_of_nonneg_left hH (by positivity)
      _ = z * B := by field_simp
  have one {E : Set Ω} : P.real E ≤ 2 := measureReal_le_one.trans (by norm_num)
  refine ⟨fun J hJ => ⟨?_, ?_⟩, fun y => ⟨?_, ?_⟩⟩
  · simp only [inverse_over]
    exact over_null hLaw h hv s J _ _
  · refine FixedTails.rescale hW hc one fun hz' => ?_
    have hz1 : 1 ≤ z / (M * K) := by rwa [one_le_div hW]
    have hJ' : ∀ i ∈ J, ∀ j ∈ J, |(i : ℝ) - j| ≤ M * D / (1 / B) := by
      intro i hi j hj
      refine (hJ i hi j hj).trans ?_
      rw [div_div_eq_mul_div, div_one, pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hM hBD hB0.le (by linarith)) hB0.le
    refine le_trans (measureReal_mono ?_) (over_tail hLaw h hv hA hs hz1 J hJ')
    intro ω hω
    obtain ⟨r, hr, y, hy, x, q, hq, hh⟩ := (inverse_over (N ω) s J (g 0) B z).mp hω
    exact ⟨r, hr, y, hy, x, q, hq, hth.trans_lt hh⟩
  · refine nullMeasurableSet_lt aemeasurable_const (aemeasurable_const.sub ?_)
    exact ((flat_meas s y).comp h.1).aemeasurable
  · refine FixedTails.rescale hW hc one fun hz' => ?_
    have hz1 : 1 ≤ z / (M * K) := by rwa [one_le_div hW]
    refine le_trans (measureReal_mono ?_) (low_tail hLaw h hA hs hz1 y)
    intro ω hω
    exact hth.trans_lt hω

end TetrominoDeposition.Sh.InverseScale
