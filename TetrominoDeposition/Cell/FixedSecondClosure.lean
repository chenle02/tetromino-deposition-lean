/-
Le Chen. FixedTests step 2, the closure: D ≤ K₀ B. Book, Chapter 15, without sequences.

For ages 1 ≤ s ≤ t the mean bound (FixedSecondMean, FixedSecondPath,
FixedSecondAnnuli) and the fluctuation bound (FixedSecondFluct, with
m = ⌈A D B⌉ and A = 4 z M₁ + 2, i.e. z ≈ A/(4M₁)) give
E|X_s| ≤ D/(12λ) + R B for X_s = S_s − s v. For ages s < 1, `CenteredScores`
gives E|X_s| ≤ ‖X_s‖₂ ≤ C(1 + s) ≤ 2 C B.

The book interpolates with third moments, ‖X‖₂ ≤ ‖X‖₁^{1/4}‖X‖₃^{3/4}. Here
the equivalent truncation X² ≤ T|X| + X⁴/T² is used, with T = λ D and the
fourth moment E X⁴ ≤ Q D⁴ from the first tails (`fourth_moment`), so
E X_s² ≤ D²/12 + λ R B D + (Q/λ²) D². If K₀ B < D this is at most D²/4,
so every ‖X_s‖₂ ≤ D/2, so D − B ≤ D/2 and D ≤ 2B ≤ K₀ B. Hence D ≤ K₀ B
in all cases. All constants are chosen before the space.

Proved here: `fixedTestsSecond : FixedTestsSecond`. It has no holes; its
inputs are only the hypotheses of `FixedTestsSecond` itself, including
`FixedMeetLower`.
-/
module

public import TetrominoDeposition.Cell.FixedSecondFluct
public import TetrominoDeposition.Cell.FixedSecondPath
public import TetrominoDeposition.Cell.FixedTestsFirstClosure
public import TetrominoDeposition.Cell.FixedTailsClosure

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell.FixedSecond

open Graphical Endgame FixedTails Shells.Variables

universe u

/-- The exponential tail below every power: e^{−x} ≤ n!/xⁿ. -/
lemma exp_neg_le_fact (n : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ (Nat.factorial n : ℝ) / x^n := by
  have h := Real.pow_div_factorial_le_exp (x := x) hx.le n
  have hf : (0:ℝ) < Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
  rw [div_le_iff₀ hf] at h
  have he := Real.exp_pos x
  rw [Real.exp_neg, le_div_iff₀ (by positivity), inv_mul_le_iff₀ he]
  linarith

/-- e^{−x} ≤ 1/x. -/
lemma exp_neg_le_inv {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 1 / x := by
  simpa using exp_neg_le_fact 1 hx

/-- X² ≤ T|X| + X⁴/T². -/
lemma trunc_sq {X T : ℝ} (hT : 0 < T) : X^2 ≤ T * |X| + X^4 / T^2 := by
  have hX4 : 0 ≤ X^4 / T^2 := by positivity
  rcases le_or_gt |X| T with h | h
  · have : X^2 ≤ T * |X| := by
      rw [← sq_abs]; nlinarith [abs_nonneg X]
    linarith
  · have hsq : T^2 ≤ X^2 := by rw [← sq_abs X]; nlinarith
    have : X^2 ≤ X^4 / T^2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg X]
    nlinarith [abs_nonneg X]

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The fourth moment from exponential tails at thresholds z K. -/
lemma fourth_moment {X : Ω → ℝ} (hX : AEMeasurable X P) {K C c : ℝ} (hK : 0 < K)
    (hC : 0 ≤ C) (hc : 0 < c)
    (ht : ∀ z : ℝ, 1 ≤ z → P.real {ω | z*K < |X ω|} ≤ C * Real.exp (-(c*z))) :
    Integrable (fun ω => X ω ^ 4) P ∧
      ∫ ω, X ω ^ 4 ∂P ≤ 2 * (1 + 40320 * C / c^8) * K^4 := by
  set L := 1 + 40320 * C / c^8 with hL
  have hL1 : 1 ≤ L := by have : 0 ≤ 40320 * C / c^8 := by positivity
                         linarith
  have hLsq : 40320 * C / c^8 ≤ L^2 := by nlinarith
  have hKL : 0 < K^4 * L := by positivity
  have hY : AEMeasurable (fun ω => X ω ^ 4) P := hX.pow_const 4
  have hlay := Chord.layer_moment (μ := P) (Y := fun ω => X ω ^ 4) hY
    (fun ω => by positivity) (p := 1) (by simp) hKL ?tails
  case tails =>
    intro r hr
    have hr0 : 0 < r := hKL.trans hr
    set q := r ^ ((4:ℕ)⁻¹ : ℝ) with hq
    have hq0 : 0 < q := Real.rpow_pos_of_pos hr0 _
    have hq4 : q^4 = r := Real.rpow_inv_natCast_pow hr0.le (by norm_num)
    have hqK : K < q := by
      by_contra hn
      have : q^4 ≤ K^4 := pow_le_pow_left₀ hq0.le (le_of_not_gt hn) 4
      nlinarith
    have hz : 1 ≤ q / K := by rw [le_div_iff₀ hK]; linarith
    have hsub : {ω | r < X ω ^ 4} ⊆ {ω | q / K * K < |X ω|} := by
      intro ω hω
      change r < X ω ^ 4 at hω
      change q / K * K < |X ω|
      rw [div_mul_cancel₀ q hK.ne']
      by_contra hn
      have : |X ω|^4 ≤ q^4 := pow_le_pow_left₀ (abs_nonneg _) (le_of_not_gt hn) 4
      rw [pow_abs, abs_of_nonneg (by positivity)] at this
      linarith
    have he := exp_neg_le_fact 8 (show 0 < c * (q / K) by positivity)
    have h8 : ((Nat.factorial 8 : ℕ) : ℝ) = 40320 := by norm_num [Nat.factorial]
    rw [h8] at he
    have hrp : r^(-2:ℝ) = 1/r^2 := by
      rw [Real.rpow_neg hr0.le, one_div]; norm_cast
    rw [hrp]
    have hq8 : q^8 = r^2 := by rw [← hq4]; ring
    calc P.real {ω | r < X ω ^ 4}
        ≤ C * Real.exp (-(c * (q / K))) := (measureReal_mono hsub).trans (ht _ hz)
      _ ≤ C * (40320 / (c * (q / K))^8) := mul_le_mul_of_nonneg_left he hC
      _ = 40320 * C / c^8 * K^8 / r^2 := by rw [← hq8]; field_simp
      _ ≤ L^2 * K^8 / r^2 := by gcongr
      _ = 1 * (K^4 * L)^2 * (1 / r^2) := by ring
  obtain ⟨iY, hEY⟩ := hlay
  exact ⟨iY, by linarith⟩

/-- in truncated form. A small first moment and a fourth moment at scale D give ‖X‖₂ ≤ D/2 when K₀
B < D. -/
lemma l2_half {X : Ω → ℝ} (hX2 : MemLp X 2 P) (hX4 : Integrable (fun ω => X ω ^ 4) P)
    {D B lam R Q K₀ : ℝ} (hD : 0 < D) (hB : 0 ≤ B) (hlam : 0 < lam) (hR : 0 ≤ R)
    (hE4 : ∫ ω, X ω ^ 4 ∂P ≤ Q * D^4) (hQ : Q / lam^2 ≤ 1/12)
    (hE1 : ∫ ω, |X ω| ∂P ≤ D / (12 * lam) + R * B)
    (hK0 : 12 * lam * R ≤ K₀) (hcase : K₀ * B < D) :
    (eLpNorm X 2 P).toReal ≤ D / 2 := by
  rw [FixedTests.l2_eq hX2, Real.sqrt_le_left (by positivity)]
  set T := lam * D with hT
  have hT0 : 0 < T := by positivity
  have iX2 : Integrable (fun ω => X ω ^ 2) P := hX2.integrable_sq
  have iA : Integrable (fun ω => |X ω|) P := (hX2.integrable (by norm_num)).abs
  have iR : Integrable (fun ω => T * |X ω| + X ω ^ 4 / T^2) P :=
    (iA.const_mul T).add (hX4.div_const _)
  have h1 : ∫ ω, X ω ^ 2 ∂P ≤ T * ∫ ω, |X ω| ∂P + (∫ ω, X ω ^ 4 ∂P) / T^2 := by
    have := integral_mono iX2 iR (fun ω => trunc_sq (X := X ω) hT0)
    rwa [integral_add (iA.const_mul T) (hX4.div_const _), integral_const_mul,
      integral_div] at this
  have hRB : lam * R * B * D ≤ D^2 / 12 := by
    have hB' : 12 * lam * R * B ≤ D := by
      have := mul_le_mul_of_nonneg_right hK0 hB
      linarith
    nlinarith
  have h2 : T * ∫ ω, |X ω| ∂P ≤ D^2 / 12 + lam * R * B * D := by
    calc T * ∫ ω, |X ω| ∂P ≤ T * (D / (12 * lam) + R * B) :=
          mul_le_mul_of_nonneg_left hE1 hT0.le
      _ = D^2 / 12 + lam * R * B * D := by rw [hT]; field_simp
  have h3 : (∫ ω, X ω ^ 4 ∂P) / T^2 ≤ D^2 / 12 := by
    rw [div_le_iff₀ (by positivity)]
    have hq : Q ≤ lam^2 / 12 := by rw [div_le_iff₀ (by positivity)] at hQ; linarith
    calc ∫ ω, X ω ^ 4 ∂P ≤ Q * D^4 := hE4
      _ ≤ lam^2 / 12 * D^4 := mul_le_mul_of_nonneg_right hq (by positivity)
      _ = D^2 / 12 * T^2 := by rw [hT]; ring
  have : (D/2)^2 = D^2/4 := by ring
  rw [this]
  linarith

set_option maxHeartbeats 800000 in
/-- Book, Chapter 15: the first allowance is at most K₀ B. -/
theorem fixedTestsSecond : FixedTestsSecond.{u} := by
  intro α hα hFM hCS hPA hML v B hv hB hinv hlim σ hσ
  -- inputs before the space
  obtain ⟨ηF, cF, CF, hηF, hcF, hCF, hFT⟩ := (fixedTailBridge.{u} α hα hPA).1
  obtain ⟨M₁, t₁, hM₁, hT₁⟩ := fixedTestsFirst.{u} α hα hFM hCS v B hv hB hinv hlim ηF hηF
  obtain ⟨ηP, AP, cP, CP, hηP, hAP, hcP, hCP, hPA'⟩ := hPA
  obtain ⟨M₂, t₂, hM₂, hT₂⟩ := fixedTestsFirst.{u} α hα hFM hCS v B hv hB hinv hlim ηP hηP
  obtain ⟨Kp, hKp⟩ := hFM
  obtain ⟨Co, hCo, hosc⟩ := spatialOscillation.{u}.1 Kp 1 le_rfl
  obtain ⟨Ccs, hCcs, hCS'⟩ := hCS
  obtain ⟨hσP, hσ0, -, -, -, ⟨Kσ, hKσ⟩, hσE⟩ := hσ
  have := hσP
  obtain ⟨CA, hCA, hpen⟩ := penalized_mean Kσ
  -- the constants
  set L4 := 1 + 40320 * CF / cF^8 with hL4
  set Q := 2 * L4 * M₁^4 with hQ_def
  have hQ0 : 0 ≤ Q := by positivity
  set lam := 12 * Q + 1 with hlam_def
  have hlam : 0 < lam := by positivity
  have hQlam : Q / lam^2 ≤ 1/12 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith only [hQ0, hlam_def]
  set θ := 1 / (36 * lam) with hθ
  have hθ0 : 0 < θ := by positivity
  set bP := 2 * (1 + 2 * CP / cP^2) * M₂ with hbP
  have hbP0 : 0 ≤ bP := by positivity
  set ε := min (1/2) (1 / (144 * lam * (bP + 1))) with hε_def
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε2 : ε ≤ 1/2 := min_le_left _ _
  have hεb : 2 * ε * bP ≤ 1 / (72 * lam) := by
    have h := min_le_right (1/2:ℝ) (1 / (144 * lam * (bP + 1)))
    rw [← hε_def] at h
    have : 2 * ε * bP ≤ 2 * (1 / (144 * lam * (bP + 1))) * bP :=
      mul_le_mul_of_nonneg_right (by linarith) hbP0
    calc 2 * ε * bP ≤ 2 * (1 / (144 * lam * (bP + 1))) * bP := this
      _ = bP / (72 * lam * (bP + 1)) := by field_simp; ring
      _ ≤ 1 / (72 * lam) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [hlam, hbP0]
  set aF := 5 + Real.sqrt (1536 * CF) / cF^2 with haF
  have haF0 : 0 < aF := by positivity
  set rr := (1 / (288 * lam * aF * M₁))^2 with hrr
  have hrr0 : 0 < rr := by positivity
  set z := max 1 (2 * CF / (cF * rr)) with hz_def
  have hz1 : 1 ≤ z := le_max_left _ _
  have hz0 : 0 < z := by linarith
  have hexp : 2 * (CF * Real.exp (-(cF * z))) ≤ rr := by
    have h1 := exp_neg_le_inv (show 0 < cF * z by positivity)
    have h2 : 2 * CF / (cF * rr) ≤ z := le_max_right _ _
    calc 2 * (CF * Real.exp (-(cF * z))) ≤ 2 * (CF * (1 / (cF * z))) := by gcongr
      _ = 2 * CF / (cF * z) := by ring
      _ ≤ rr := by
          rw [div_le_iff₀ (by positivity)]
          rw [div_le_iff₀ (by positivity)] at h2
          nlinarith only [h2]
  have hsq_exp : Real.sqrt (2 * (CF * Real.exp (-(cF * z)))) ≤ 1 / (288 * lam * aF * M₁) := by
    rw [Real.sqrt_le_left (by positivity)]; exact hexp
  set A := 4 * z * M₁ + 2 with hA
  have hA0 : 0 < A := by positivity
  set R := Co^2 * A / θ + 2 * CA / ε^3 + 2 * Ccs with hR
  have hR0 : 0 ≤ R := by positivity
  set K₀ := max 2 (12 * lam * R) with hK₀
  obtain ⟨t₃, ht₃⟩ := Filter.eventually_atTop.1 ((Filter.tendsto_atTop.1 hlim) 1)
  refine ⟨K₀, max (max t₁ t₂) (max t₃ 1), le_trans one_le_two (le_max_left _ _), ?_⟩
  intro Ω _ P _ N M hm t ht
  have ht1' : t₁ ≤ (t:ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
  have ht2' : t₂ ≤ (t:ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
  have ht3' : t₃ ≤ (t:ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
  have hB1 : 1 ≤ B t := ht₃ t ht3'
  have hvt := hv Ω P N M hm
  set d := Real.sqrt (α:ℝ) with hd
  have hd0 : 0 < d := Real.sqrt_pos.2 hα
  set D := firstAllowance P N M (v 0) B t with hD_def
  obtain ⟨hαt, hBpos, hdB, hBD, hdK1, hdir1⟩ := hT₁ Ω P N M hm t ht1'
  obtain ⟨-, -, -, -, hdK2, hdir2⟩ := hT₂ Ω P N M hm t ht2'
  have hD0 : 0 < D := by linarith
  set h := 1 / B t with hh_def
  have hh0 : 0 < h := by positivity
  have hdh : 0 < d * h := by positivity
  set K₁ := M₁ * D with hK₁
  set K₂ := M₂ * D with hK₂
  have hK₁0 : 0 < K₁ := by positivity
  have hK₂0 : 0 < K₂ := by positivity
  -- the first tails at allowance K₁
  have hrisk : ∀ s : Time, s ≤ t → ∀ (y : ℤ) (z : ℝ), 1 ≤ z →
      flatRisk P N M (v 0) s y (z*K₁) (z*K₁/h) ≤ CF * Real.exp (-(cF*z)) := by
    have H := hFT Ω P N M hm
    dsimp only at H
    rw [hvt] at H
    exact H t h K₁ hαt hdh hdB hdK1 hdir1
  -- the testExcess tails at allowance K₂
  have hexc : ∀ z : ℝ, 1 ≤ z →
      P.real (testExcess N M (v 0) t h K₂ z 0 0) ≤ CP * Real.exp (-(cP*z)) := by
    have H := hPA' Ω P N M hm
    dsimp only at H
    rw [hvt] at H
    intro z hz
    exact ((H t h K₂ hαt hdh hdB hdK2 hdir2).2 z hz).1 0 0 le_rfl (by simp; positivity)
  -- the stationary term
  obtain ⟨hbdd, hΦi, hΦ⟩ := hpen σ hσ0 hKσ (B t) ε hB1 hε0 (by linarith)
  -- per age: E|X_s| ≤ D/(12 lam) + R B
  have hE1 : ∀ s : Time, s ≤ t →
      ∫ ω, |scoreFromZero N (marks ∘ M) .output 0 0 s ω - (s:ℝ) * v 0| ∂P ≤
        D / (12 * lam) + R * B t := by
    intro s hst
    have hmem := (hCS' Ω P N M hm s).1
    have hnorm := (hCS' Ω P N M hm s).2
    simp only [hvt] at hmem hnorm
    rcases lt_or_ge (s:ℝ) 1 with hs1 | hs1
    · -- small ages
      have h1 := (FixedTests.l1_le_l2 hmem).trans hnorm
      have h2 : Ccs * (1 + (s:ℝ)) ≤ 2 * Ccs * B t := by
        have h12 : 1 + (s:ℝ) ≤ 2 * B t := by linarith only [hs1, hB1]
        have := mul_le_mul_of_nonneg_left h12 hCcs.le
        linarith only [this]
      have hRc : 2 * Ccs ≤ R := by
        have : 0 ≤ Co^2 * A / θ + 2 * CA / ε^3 := by positivity
        rw [hR]; linarith
      have h3 : 2 * Ccs * B t ≤ R * B t := mul_le_mul_of_nonneg_right hRc (by linarith)
      have h4 : 0 ≤ D / (12 * lam) := by positivity
      linarith only [h1, h2, h3, h4]
    · -- ages s ≥ 1: mean and fluctuations
      let S := scoreFromZero N (marks ∘ M) .output 0 0 s
      let H : Ω → ℝ := fun ω => height (N ω) (M ω) s 0 0
      have hHS : ∀ᵐ ω ∂P, S ω = H ω := by
        filter_upwards [search_event hm.1] with ω hω
        exact flat_window hω.1 (marks (M ω)) (initialWindow s) 0
      have iS : Integrable S P := Competition.score_int hm s 0 0
      -- the mean
      have hlow : ∫ ω, S ω ∂P ≤ (s:ℝ) * v 0 := by
        have := mean_lower hm s
        rw [hvt] at this
        exact this
      have hσs := (hσE Ω P N M hm s).2 0
      have hcpl := coupling hm s hσ0 hσs.1 hσs.2 hBpos hε0.le (by linarith) hbdd hΦi
      have htm := tilt_mean hm hst hh0 hK₂0 hcP hCP.le hexc
      have e11 : 1 / h = B t := by rw [hh_def, one_div_one_div]
      rw [e11] at htm
      have hgap := gap hcpl hlow hΦ (le_trans htm (le_of_eq rfl)) hε0.le hε2
      -- the fluctuations
      set m := ⌈A * D * B t⌉₊ with hm_def
      have hADB : 1 ≤ D * B t := one_le_mul_of_one_le_of_one_le (hB1.trans hBD) hB1
      have hA2 : 2 ≤ A := by
        have : 0 ≤ 4 * z * M₁ := by positivity
        rw [hA]; linarith only [this]
      have hADB2 : 2 ≤ A * D * B t := by
        have := mul_le_mul hA2 hADB (by norm_num) hA0.le
        rw [mul_assoc]; linarith only [this]
      have hm1 : 1 ≤ m :=
        Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by linarith only [hADB2])).ne'
      have hmle : (m:ℝ) ≤ 2 * (A * D * B t) := by
        have := Nat.ceil_lt_add_one (show 0 ≤ A * D * B t by linarith only [hADB2])
        linarith only [this, hADB2]
      have hmge : A * D * B t ≤ m := Nat.le_ceil _
      have hzm : z * K₁ / h ≤ ((m:ℝ) - 1) / 2 := by
        rw [hh_def, div_div_eq_mul_div, div_one, hK₁]
        rw [le_div_iff₀ (by norm_num)]
        have hp : 0 ≤ z * M₁ * (D * B t) := by positivity
        have : z * (M₁ * D) * B t * 2 + 1 ≤ A * D * B t := by
          rw [hA]; nlinarith only [hp, hADB]
        linarith only [this, hmge]
      have hosc' := hosc Ω P (fun ω i => scoreFromZero N (marks ∘ M) .output 0 i s ω)
        (hKp Ω P N M hm s hs1) m hm1 0
      have hfl : ∫ ω, |H ω - ∫ ω', H ω' ∂P| ∂P ≤ Co * Real.sqrt m +
          2 * (4 * aF * K₁) * Real.sqrt (2 * (CF * Real.exp (-(cF * z)))) :=
        fluct hm hML s hK₁0 hCF.le hcF hm1 hz1 hzm (fun y z hz => hrisk s hst y z hz) hosc'
      -- E|S − E S| from the height
      have eint : ∫ ω, S ω ∂P = ∫ ω, H ω ∂P := integral_congr_ae hHS
      have eabs : ∫ ω, |S ω - ∫ ω', S ω' ∂P| ∂P = ∫ ω, |H ω - ∫ ω', H ω' ∂P| ∂P := by
        rw [eint]
        exact integral_congr_ae (by filter_upwards [hHS] with ω hω; rw [hω])
      -- the oscillation term by AM-GM
      have hosc_amgm : Co * Real.sqrt m ≤ θ * D / 2 + Co^2 * A * B t / θ := by
        have e : Co * Real.sqrt m = Real.sqrt (Co^2 * m) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hCo.le]
        rw [e, Real.sqrt_le_left (by positivity)]
        have huv : (θ * D / 2) * (Co^2 * A * B t / θ) = Co^2 * A * D * B t / 2 := by
          field_simp
        have : Co^2 * (m:ℝ) ≤ Co^2 * (2 * (A * D * B t)) :=
          mul_le_mul_of_nonneg_left hmle (by positivity)
        nlinarith only [sq_nonneg (θ * D / 2 - Co^2 * A * B t / θ), huv, this]
      have hexp_term : 2 * (4 * aF * K₁) * Real.sqrt (2 * (CF * Real.exp (-(cF * z)))) ≤
          D / (36 * lam) := by
        calc 2 * (4 * aF * K₁) * Real.sqrt (2 * (CF * Real.exp (-(cF * z))))
            ≤ 2 * (4 * aF * K₁) * (1 / (288 * lam * aF * M₁)) :=
              mul_le_mul_of_nonneg_left hsq_exp (by positivity)
          _ = D / (36 * lam) := by rw [hK₁]; field_simp; ring
      -- assemble E|X_s|
      have hsplit : ∫ ω, |S ω - (s:ℝ) * v 0| ∂P ≤
          ∫ ω, |S ω - ∫ ω', S ω' ∂P| ∂P + ((s:ℝ) * v 0 - ∫ ω, S ω ∂P) := by
        have i1 : Integrable (fun ω => |S ω - ∫ ω', S ω' ∂P|) P :=
          (iS.sub (integrable_const _)).abs
        have : ∫ ω, |S ω - (s:ℝ) * v 0| ∂P ≤
            ∫ ω, (|S ω - ∫ ω', S ω' ∂P| + ((s:ℝ) * v 0 - ∫ ω, S ω ∂P)) ∂P :=
          integral_mono (iS.sub (integrable_const _)).abs
          (i1.add (integrable_const ((s:ℝ) * v 0 - ∫ ω, S ω ∂P)))
          (fun ω => by
            have := abs_sub_le (S ω) (∫ ω', S ω' ∂P) ((s:ℝ) * v 0)
            rw [abs_sub_comm (∫ ω', S ω' ∂P) ((s:ℝ) * v 0),
              abs_of_nonneg (sub_nonneg.2 hlow)] at this
            exact this)
        rwa [integral_add i1 (integrable_const _), integral_const, probReal_univ,
          one_smul] at this
      have hmean : (s:ℝ) * v 0 - ∫ ω, S ω ∂P ≤
          2 * (CA * B t / ε^3 + ε * (2 * (1 + 2 * CP / cP^2) * K₂)) := hgap.2
      have hθD : θ * D / 2 = D / (72 * lam) := by rw [hθ]; field_simp; ring
      have hεD : 2 * (ε * (2 * (1 + 2 * CP / cP^2) * K₂)) = 2 * ε * bP * D := by
        rw [hbP, hK₂]; ring
      have hεD' : 2 * ε * bP * D ≤ D / (72 * lam) := by
        have := mul_le_mul_of_nonneg_right hεb hD0.le
        calc 2 * ε * bP * D ≤ 1 / (72 * lam) * D := this
          _ = D / (72 * lam) := by ring
      have hRB : Co^2 * A * B t / θ + 2 * (CA * B t / ε^3) ≤ R * B t := by
        rw [hR]
        have : Co^2 * A * B t / θ + 2 * (CA * B t / ε^3) =
            (Co^2 * A / θ + 2 * CA / ε^3) * B t := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
          (by linarith only [hB1])
      have hD12 : D / (72 * lam) + D / (36 * lam) + D / (72 * lam) ≤ D / (12 * lam) := by
        have e : D / (72 * lam) + D / (36 * lam) + D / (72 * lam) = D / (18 * lam) := by
          field_simp; ring
        rw [e]
        exact div_le_div_of_nonneg_left hD0.le (by positivity) (by linarith only [hlam])
      change ∫ ω, |S ω - (s:ℝ) * v 0| ∂P ≤ _
      rw [eabs] at hsplit
      linarith only [hsplit, hfl, hosc_amgm, hexp_term, hmean, hεD, hεD', hθD, hRB, hD12]
  -- the fourth moment at each age
  have hE4 : ∀ s : Time, s ≤ t →
      Integrable (fun ω => (scoreFromZero N (marks ∘ M) .output 0 0 s ω - (s:ℝ) * v 0) ^ 4) P ∧
      ∫ ω, (scoreFromZero N (marks ∘ M) .output 0 0 s ω - (s:ℝ) * v 0) ^ 4 ∂P ≤ Q * D^4 := by
    intro s hst
    have hX : AEMeasurable (fun ω => scoreFromZero N (marks ∘ M) .output 0 0 s ω -
        (s:ℝ) * v 0) P :=
      ((Competition.score_int hm s 0 0).sub (integrable_const _)).aestronglyMeasurable.aemeasurable
    obtain ⟨i4, h4⟩ := fourth_moment hX hK₁0 hCF.le hcF fun z hz =>
      (point_tail hm (z*K₁) (z*K₁/h)).trans (hrisk s hst 0 z hz)
    refine ⟨i4, h4.trans (le_of_eq ?_)⟩
    rw [hK₁, hQ_def]; ring
  -- the closure
  by_contra hcase'
  have hcase : K₀ * B t < D := lt_of_not_ge hcase'
  have hK0R : 12 * lam * R ≤ K₀ := le_max_right _ _
  have hK02 : 2 ≤ K₀ := le_max_left _ _
  have hhalf : ∀ s : Set.Iic t,
      (eLpNorm (fun ω => scoreFromZero N (marks ∘ M) .output 0 0 s ω - (s:ℝ) * v 0) 2 P).toReal
        ≤ D / 2 := by
    rintro ⟨s, hs⟩
    have hmem := (hCS' Ω P N M hm s).1
    simp only [hvt] at hmem
    obtain ⟨i4, h4⟩ := hE4 s hs
    exact l2_half hmem i4 hD0 (by linarith) hlam hR0 h4 hQlam (hE1 s hs) hK0R hcase
  have hsup : D - B t ≤ D / 2 := by
    have : D - B t = ⨆ s : Set.Iic t,
        (eLpNorm (fun ω => scoreFromZero N (marks ∘ M) .output 0 0 s ω - (s:ℝ) * v 0) 2 P).toReal := by
      rw [hD_def, firstAllowance]; ring
    rw [this]
    have : Nonempty (Set.Iic t) := ⟨⟨0, (zero_le : (0:Time) ≤ t)⟩⟩
    exact ciSup_le hhalf
  have : D ≤ K₀ * B t := by nlinarith only [hsup, hK02, hBpos]
  linarith only [this, hcase]

end TetrominoDeposition.Cell.FixedSecond
