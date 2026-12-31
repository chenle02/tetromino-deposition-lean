/-
Le Chen. The squares of one flat block and of its confined version. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.SquareBlocksMoment
public import TetrominoDeposition.Cell.SquareBlocksTime
public import TetrominoDeposition.Cell.BlockCompareClosure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Cell.SquareBlocksProof

open Graphical Endgame BlockCompareProof

universe u

/-- The exponential of m^(1/4) beats every power of m. -/
lemma power_decay (G : ℝ) (Q : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, G * (m:ℝ) ^ Q * Real.exp (-(c * (m:ℝ) ^ ((1:ℝ)/4))) ≤ 1 := by
  have h1 : Tendsto (fun m : ℕ => c * (m:ℝ) ^ ((1:ℝ)/4)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
  have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (4*Q)).comp h1).const_mul
    (G / c ^ (4*Q))
  rw [mul_zero] at h2
  filter_upwards [h2.eventually_le_const one_pos] with m hm
  refine le_trans (le_of_eq ?_) hm
  have e : ((m:ℝ) ^ ((1:ℝ)/4)) ^ (4*Q) = (m:ℝ) ^ Q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m), ← Real.rpow_natCast]
    congr 1
    push_cast; ring
  simp only [Function.comp, mul_pow, e]
  field_simp

/-- For large m the exceptional probability is below any negative power of m. -/
lemma risk_small {C c A : ℝ} (hC : 0 < C) (hc : 0 < c) (hA : 0 < A) (q p : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ S : ℕ, 1 ≤ S → S ≤ m ^ q →
      (2 * (S:ℝ) + 4) * (C * Real.exp (-(c * ((m:ℝ) ^ ((1:ℝ)/4) / 128)))) ≤
        (1/(m:ℝ)) ^ 2 / (A * (S:ℝ) ^ (2*p)) := by
  filter_upwards [power_decay (6*C*A) (q + q*(2*p) + 2) (show 0 < c/128 by positivity),
    eventually_ge_atTop 1] with m hm hm1 S hS hSm
  have m0 : (0:ℝ) < m := by exact_mod_cast hm1
  have S1 : (1:ℝ) ≤ S := by exact_mod_cast hS
  have S0 : (0:ℝ) < S := by linarith
  have hSm' : (S:ℝ) ≤ (m:ℝ) ^ q := by exact_mod_cast hSm
  rw [show c * ((m:ℝ) ^ ((1:ℝ)/4) / 128) = c/128 * (m:ℝ) ^ ((1:ℝ)/4) by ring]
  set E := Real.exp (-(c/128 * (m:ℝ) ^ ((1:ℝ)/4)))
  have E0 : 0 < E := Real.exp_pos _
  rw [one_div, inv_pow, le_div_iff₀ (by positivity), inv_eq_one_div, le_div_iff₀ (by positivity)]
  calc _ ≤ (6 * (S:ℝ)) * (C * E) * (A * (S:ℝ) ^ (2*p)) * (m:ℝ) ^ 2 := by
        gcongr; linarith
    _ ≤ (6 * (m:ℝ) ^ q) * (C * E) * (A * ((m:ℝ) ^ q) ^ (2*p)) * (m:ℝ) ^ 2 := by gcongr
    _ = 6*C*A * (m:ℝ) ^ (q + q*(2*p) + 2) * E := by
        rw [pow_add, pow_add, pow_mul]; ring
    _ ≤ 1 := hm

/-- The estimates for one confined block, uniform in its position. The time and the
radius depend on m and l only. -/
lemma confined_block {α : unitInterval} {v B : ℝ → ℝ} (hB : PhysicalScaleProps v B)
    (hg : ∃ a c t₀ : ℝ, 0 < a ∧ 0 < c ∧ ∀ t, t₀ ≤ t → c * t ^ a ≤ B t)
    (hF : FixedTailBounds.{u} α v B) (hflat : FlatSpatialMoments.{u} α) (t₁ : ℝ) (K : ℕ) :
    ∃ (C : ℝ) (m₀ : ℕ), 0 < C ∧ 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → ∀ l : ℕ, 1 ≤ l → l ≤ m ^ K →
      ∃ S r : ℕ, t₁ ≤ S ∧ 0 < B S ∧ (l:ℝ) * (m:ℝ) ^ ((1:ℝ)/4) ≤ B S ^ 2 ∧
        (r:ℝ) ≤ l * Real.sqrt m / 8 ∧
        ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M → ∀ y : ℤ,
          let F := fun ω => (Endgame.height (N ω) (M ω) (S:Time) (y+l) 0 -
            Endgame.height (N ω) (M ω) (S:Time) y 0) / Real.sqrt l
          let Y := fun ω => (limited .path (y+l) r (N ω) (M ω) (S:Time) 0 -
            limited .path y r (N ω) (M ω) (S:Time) 0) / Real.sqrt l
          AEMeasurable Y P ∧
          MemLp (fun ω => F ω ^ 2 - Y ω ^ 2) 2 P ∧
          (∫ ω, (F ω ^ 2 - Y ω ^ 2) ^ 2 ∂P) ≤ C * (m:ℝ) ^ (-(1:ℝ)/28) ∧
          Integrable (fun ω => Y ω ^ 4) P ∧ (∫ ω, Y ω ^ 4 ∂P) ≤ C := by
  obtain ⟨t₀, C, c, hC, hc, hT, hI⟩ := height_tail hF
  obtain ⟨A₁, hA₁, hM₁⟩ := height_moment hC hc hB hT (2*1)
  obtain ⟨A₈, hA₈, hM₈⟩ := height_moment hC hc hB hT (2*8)
  obtain ⟨Kf, hKf⟩ := hflat
  obtain ⟨q, m₁, hm₁, htime⟩ := time_choice hB hg K (max t₀ (max t₁ 1))
  have hroot : Tendsto (fun m : ℕ => (m:ℝ) ^ ((1:ℝ)/4)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨m₂, hm₂⟩ := eventually_atTop.mp ((risk_small hC hc hA₁ q 1).and
    ((risk_small hC hc hA₈ q 8).and (hroot.eventually_ge_atTop (128 * (|v 0| + 1)))))
  set K₁ := max (Kf 8) 1 with hK₁
  have hk1 : Kf 8 ≤ K₁ := le_max_left _ _
  have hk2 : 1 ≤ K₁ := le_max_right _ _
  refine ⟨2 * (256 * (256 * (256 * K₁))), max m₁ m₂, by positivity,
    hm₁.trans (le_max_left _ _), ?_⟩
  intro m hm l hl hlm
  obtain ⟨S, hS1, hSt, hw1, hw2, hSq⟩ := htime m ((le_max_left _ _).trans hm) l hl hlm
  obtain ⟨hr1, hr8, hbig⟩ := hm₂ m ((le_max_right _ _).trans hm)
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm₁.trans ((le_max_left _ _).trans hm)
  have m0 : (0:ℝ) < m := by linarith
  have l1 : (1:ℝ) ≤ l := by exact_mod_cast hl
  have l0 : (0:ℝ) < l := by linarith
  have s1 : 1 ≤ Real.sqrt l := Real.one_le_sqrt.mpr l1
  have s0 : 0 < Real.sqrt l := by linarith
  have hSt0 : t₀ ≤ S := (le_max_left _ _).trans hSt
  have S1 : (1:ℝ) ≤ S := by exact_mod_cast hS1
  have eS : (((S:ℕ):Time):ℝ) = S := by simp
  have hBS : 0 < B S := hB.1 S (by linarith)
  set M₄ := (m:ℝ) ^ ((1:ℝ)/4) with hM₄
  have hv0 := abs_nonneg (v 0)
  have M4 : 128 ≤ M₄ := by linarith
  set r := ⌊(l:ℝ) * Real.sqrt m / 8⌋₊ with hr
  refine ⟨S, r, (le_max_left _ _).trans ((le_max_right _ _).trans hSt), hBS, hw1,
    Nat.floor_le (by positivity), ?_⟩
  -- the radius against the width
  have hB1 : 1 ≤ B S := by
    by_contra! h
    have : B S ^ 2 < 1 := by nlinarith
    nlinarith
  have hrad : 3 * (M₄ / 128 * B S) + |v 0| < ((r:ℝ) + 1) / (2 * B S) := by
    have h1 : (l:ℝ) * Real.sqrt m / 8 < (r:ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : Real.sqrt m = M₄ ^ 2 := by
      rw [hM₄, ← Real.rpow_natCast, ← Real.rpow_mul m0.le, Real.sqrt_eq_rpow]; norm_num
    rw [h2] at h1
    rw [lt_div_iff₀ (by positivity)]
    have h3 : |v 0| < M₄ / 128 * B S := by nlinarith
    have h4 : (3 * (M₄ / 128 * B S) + |v 0|) * (2 * B S) < M₄ / 16 * B S ^ 2 := by
      nlinarith
    have h5 : M₄ / 16 * B S ^ 2 ≤ (l:ℝ) * M₄ ^ 2 / 8 := by nlinarith
    linarith
  intro Ω _ P _ N M hc' y F Y
  have mH : ∀ z, AEMeasurable (fun ω => Endgame.height (N ω) (M ω) (S:Time) z 0) P := fun z =>
    ((FixedVariance.site_integrable hc' (S:Time) z).1.congr
      (FixedVariance.site_eq hc' (S:Time) z).symm).aemeasurable
  have mL : ∀ z, AEMeasurable (fun ω => limited .path z r (N ω) (M ω) (S:Time) 0) P :=
    fun z => confined_meas hc' z r _
  have hbd : ∀ z, ∀ᵐ ω ∂P, 0 ≤ limited .path z r (N ω) (M ω) (S:Time) 0 ∧
      limited .path z r (N ω) (M ω) (S:Time) 0 ≤ Endgame.height (N ω) (M ω) (S:Time) z 0 :=
    fun z => by
      filter_upwards [search_event hc'.1] with ω hω
      exact limited_bounds hω.1 _ _ _ _
  have hrisk := fun z => exit_risk hC hT hc' (hI Ω P N M hc') hSt0 z
    (K := M₄ / 128) (by linarith) hrad
  let E := fun (z : ℤ) ω => Endgame.height (N ω) (M ω) (S:Time) z 0 -
    limited .path z r (N ω) (M ω) (S:Time) 0
  have em : 1/(m:ℝ) ≤ 1 := (div_le_one m0).mpr m1
  have E1 : ∀ z, Integrable (fun ω => |E z ω| ^ 1) P ∧ (∫ ω, |E z ω| ^ 1 ∂P) ≤ 1/(m:ℝ) :=
    fun z => rare_error one_ne_zero (by positivity) (by positivity) (mH z) (mL z) (hbd z)
      (hM₁ hc' S hS1 hSt0 z).1 (hM₁ hc' S hS1 hSt0 z).2 ((hrisk z).trans (hr1 S hS1 hSq))
  have E8 : ∀ z, Integrable (fun ω => |E z ω| ^ 8) P ∧ (∫ ω, |E z ω| ^ 8 ∂P) ≤ 1 :=
    fun z => by
      obtain ⟨h1, h2⟩ := rare_error (by norm_num : 8 ≠ 0) (by positivity)
        (show 0 < 1/(m:ℝ) by positivity) (mH z) (mL z) (hbd z)
        (hM₈ hc' S hS1 hSt0 z).1 (hM₈ hc' S hS1 hSt0 z).2 ((hrisk z).trans (hr8 S hS1 hSq))
      exact ⟨h1, h2.trans em⟩
  simp only [pow_one] at E1
  have mE : ∀ z, AEMeasurable (E z) P := fun z => (mH z).sub (mL z)
  have mF : AEMeasurable F P := ((mH _).sub (mH _)).div_const _
  have mY : AEMeasurable Y P := ((mL _).sub (mL _)).div_const _
  -- the difference U = F - Y
  let U := fun ω => (E (y+l) ω + -E y ω) / Real.sqrt l
  have mU : AEMeasurable U P := ((mE _).add (mE _).neg).div_const _
  have eU : ∀ ω, U ω = F ω - Y ω := fun ω => by simp only [U, E, F, Y]; ring
  have hdiv : ∀ x : ℝ, |x / Real.sqrt l| ≤ |x| := fun x => by
    rw [abs_div, abs_of_pos s0]; exact div_le_self (abs_nonneg _) s1
  have iE : Integrable (fun ω => |E (y+l) ω| + |E y ω|) P := (E1 _).1.add (E1 _).1
  have hU1 : ∀ ω, |U ω| ≤ |E (y+l) ω| + |E y ω| := fun ω =>
    (hdiv _).trans ((abs_add_le _ _).trans_eq (by rw [abs_neg]))
  have iU : Integrable U P := iE.mono' mU.aestronglyMeasurable (Eventually.of_forall hU1)
  have hU : (∫ ω, |U ω| ∂P) ≤ 2 * (m:ℝ) ^ (-(1:ℝ)/8) := by
    refine (integral_mono iU.abs iE hU1).trans ?_
    rw [integral_add (E1 _).1 (E1 _).1]
    have h1 : 1/(m:ℝ) ≤ (m:ℝ) ^ (-(1:ℝ)/8) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le m1 (by norm_num)
    linarith [(E1 (y+l)).2, (E1 y).2]
  have nE : Integrable (fun ω => |-E y ω| ^ 8) P ∧ (∫ ω, |-E y ω| ^ 8 ∂P) ≤ 1 := by
    simpa only [abs_neg] using E8 y
  have hU8 : Integrable (fun ω => |U ω| ^ 8) P ∧ (∫ ω, |U ω| ^ 8 ∂P) ≤ 256 * K₁ := by
    obtain ⟨h1, h2⟩ := eighth_add (mE (y+l)).aestronglyMeasurable (mE y).neg.aestronglyMeasurable
      (E8 (y+l)).1 (E8 (y+l)).2 nE.1 nE.2
    have hle : ∀ ω, |U ω| ^ 8 ≤ |E (y+l) ω + -E y ω| ^ 8 := fun ω =>
      pow_le_pow_left₀ (abs_nonneg _) (hdiv _) 8
    have i : Integrable (fun ω => |U ω| ^ 8) P :=
      h1.mono' (mU.norm.pow_const 8).aestronglyMeasurable (Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (by positivity)]; exact hle ω)
    exact ⟨i, (integral_mono i h1 hle).trans (h2.trans (by linarith))⟩
  have hF8 : Integrable (fun ω => |F ω| ^ 8) P ∧ (∫ ω, |F ω| ^ 8 ∂P) ≤ 256 * K₁ := by
    obtain ⟨h1, h2⟩ := eighth_div s0 (hKf Ω P N M hc' (S:Time) (by rw [eS]; exact S1) 8
      (by norm_num) y l hl)
    have he : (fun ω => |(scoreFromZero N (marks ∘ M) .output 0 (y+l) (S:Time) ω -
        scoreFromZero N (marks ∘ M) .output 0 y (S:Time) ω) / Real.sqrt l| ^ 8) =ᵐ[P]
        fun ω => |F ω| ^ 8 := by
      filter_upwards [FixedVariance.site_eq hc' (S:Time) (y+l),
        FixedVariance.site_eq hc' (S:Time) y] with ω a b
      simp only [F]; rw [a, b]
    exact ⟨h1.congr he, (integral_congr_ae he).symm.trans_le (h2.trans (by linarith))⟩
  have nU : Integrable (fun ω => |-U ω| ^ 8) P ∧ (∫ ω, |-U ω| ^ 8 ∂P) ≤ 256 * K₁ := by
    simpa only [abs_neg] using hU8
  have hY8 : Integrable (fun ω => |Y ω| ^ 8) P ∧ (∫ ω, |Y ω| ^ 8 ∂P) ≤ 256 * (256 * K₁) := by
    have h := eighth_add mF.aestronglyMeasurable mU.neg.aestronglyMeasurable
      hF8.1 hF8.2 nU.1 nU.2
    have e : ∀ ω, F ω + (-U) ω = Y ω := fun ω => by
      rw [Pi.neg_apply, eU]; ring
    simpa only [e] using h
  have hV8 := eighth_add mF.aestronglyMeasurable mY.aestronglyMeasurable
    hF8.1 (hF8.2.trans (by linarith : 256 * K₁ ≤ 256 * (256 * K₁))) hY8.1 hY8.2
  have h := product_bound (P := P) (U := U) (V := fun ω => F ω + Y ω)
    (a := 2 * (m:ℝ) ^ (-(1:ℝ)/8)) (K := 256 * (256 * (256 * K₁))) (by positivity) (by linarith)
    mU.aestronglyMeasurable (mF.add mY).aestronglyMeasurable iU hU
    hU8.1 (hU8.2.trans (by linarith)) hV8.1 hV8.2
  have eD : ∀ ω, U ω * (F ω + Y ω) = F ω ^ 2 - Y ω ^ 2 := fun ω => by rw [eU]; ring
  simp only [eD] at h
  refine ⟨mY, h.1, h.2.trans ?_, ?_⟩
  · rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul m0.le]
    have h1 : (2:ℝ) ^ ((2:ℝ)/7) ≤ 2 := by
      calc _ ≤ (2:ℝ) ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    rw [show -(1:ℝ)/8 * (2/7) = -(1:ℝ)/28 by norm_num]
    have h2 : 0 ≤ (m:ℝ) ^ (-(1:ℝ)/28) := by positivity
    calc _ ≤ 2 * (m:ℝ) ^ (-(1:ℝ)/28) * (256 * (256 * (256 * K₁))) := by gcongr
      _ = _ := by ring
  · have hle : ∀ ω, Y ω ^ 4 ≤ 1 + |Y ω| ^ 8 := fun ω => by
      have : |Y ω| ^ 8 = (Y ω ^ 4) ^ 2 := by
        rw [← pow_mul, show 4 * 2 = 2 * 4 by norm_num, show 8 = 2 * 4 by norm_num, pow_mul,
          sq_abs, ← pow_mul]
      rw [this]; nlinarith [sq_nonneg (Y ω ^ 4 - 1)]
    have iR := (integrable_const (μ := P) (1:ℝ)).add hY8.1
    have i : Integrable (fun ω => Y ω ^ 4) P :=
      iR.mono' (mY.pow_const 4).aestronglyMeasurable (Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (by positivity)]; exact hle ω)
    refine ⟨i, (integral_mono i iR hle).trans ?_⟩
    refine (integral_add (integrable_const _) hY8.1).trans_le ?_
    rw [integral_const, probReal_univ, one_smul]
    linarith [hY8.2]

end TetrominoDeposition.Cell.SquareBlocksProof
