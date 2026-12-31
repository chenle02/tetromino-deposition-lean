/-
Bottom straight-score box family on dyadic scale `eBotIdx`, with measurability, a.e.
equivalence and its `total_prob_absorb` probability bound.
-/

module

public import TetrominoDeposition.Mix.SlopeRange.BandLevelsProb

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Classical
set_option maxHeartbeats 800000

namespace TetrominoDeposition.Mix.SlopeRange

open Graphical TetrominoDeposition.Mix
open Ages (Diagram)

universe v

/-- Scale index at which the bottom straight-score tests are placed (`2^10 = 1024`). -/
def eBotIdx : ℕ := 10

lemma dyadR_bot (Y : ℝ) : dyadR Y eBotIdx = 1024 * Y := by
  unfold dyadR eBotIdx
  norm_num

/-- Bottom age `min tval Y`. -/
def botA0 (ctx : SlopeCtx) : ℝ := min ctx.tval ctx.Y

/-- Bottom depth-test reach `32 Y`. -/
def botL (ctx : SlopeCtx) : ℝ := 32 * ctx.Y

/-- Bottom raw score rate before scaling by `1024`. -/
def botRawL : ℝ := (1 / (4 * (1 + stickyGain 1) ^ 2)) / 16

/-- Rate in the `b^(2P) R^(1-om/2)` term of `total_prob_absorb` for the bottom score term. -/
def botRate1 : ℝ := botRawL / 1024

/-- Rate in the linear `R` term of `total_prob_absorb` for the bottom depth term. -/
def botRate2 : ℝ := (1 : ℝ) / 1024

lemma botRawL_pos : 0 < botRawL := by
  unfold botRawL
  have hg : (0 : ℝ) < 1 + stickyGain 1 := by
    have : (0 : ℝ) < stickyGain 1 := by unfold stickyGain; positivity
    linarith
  positivity

lemma botRate1_pos : 0 < botRate1 := div_pos botRawL_pos (by norm_num)

lemma botRate2_pos : 0 < botRate2 := by unfold botRate2; norm_num

/-- The bottom box test family on domain `Z`. -/
def botBoxFam (ctx : SlopeCtx) (Z : Set ℤ) : Set (Z → Graphical.Time → ℕ × ℝ) :=
  bottomBoxFamily ctx.ρ Z (lvAS ctx.tval (botA0 ctx)) (lvRS (botA0 ctx))
    (ctx.u 0) (botA0 ctx) ctx.i ctx.m (ctx.b * ctx.Y / 4) ctx.mn (botL ctx)

lemma botBoxFam_measurable (ctx : SlopeCtx) (Z : Set ℤ) : MeasurableSet (botBoxFam ctx Z) := by
  unfold botBoxFam
  apply bottomBox_measurable

private lemma bot_hyps (ctx : SlopeCtx) (htpos : 0 < (ctx.t : ℝ)) :
    (↑(lvAS ctx.tval (botA0 ctx)) : ℝ) = ctx.tval - botA0 ctx ∧
      (↑(lvRS (botA0 ctx)) : ℝ) = botA0 ctx ∧
      (ctx.t - (dyadR ctx.Y eBotIdx).toNNReal) ≤ lvAS ctx.tval (botA0 ctx) ∧
      lvAS ctx.tval (botA0 ctx) + lvRS (botA0 ctx) ≤ ctx.t ∧
      0 ≤ botL ctx ∧
      (∀ y ∈ Finset.Icc (ctx.i - (ctx.m : ℤ)) (ctx.i + (ctx.m : ℤ)), ∀ z : ℤ,
        |z - y| ≤ ((reachD (botL ctx) : ℕ) : ℤ) → z ∈ closeSites ctx.i (dyadR ctx.Y eBotIdx)) ∧
      0 < botA0 ctx ∧ botA0 ctx ≤ ctx.tval ∧ botA0 ctx ≤ ctx.Y ∧
        12 * (1 + botA0 ctx) ≤ botL ctx := by
  have ht0 : (0 : ℝ) < ctx.tval := by rw [← ctx.htval]; exact htpos
  have hY1 := ctx.hY1
  have hY0 : (0 : ℝ) < ctx.Y := by linarith
  have ha0pos : 0 < botA0 ctx := lt_min ht0 hY0
  have ha0t : botA0 ctx ≤ ctx.tval := min_le_left _ _
  have ha0Y : botA0 ctx ≤ ctx.Y := min_le_right _ _
  have hLun : botL ctx = 32 * ctx.Y := rfl
  have hL0 : (0 : ℝ) ≤ botL ctx := by linarith
  have hLreach : 12 * (1 + botA0 ctx) ≤ botL ctx := by linarith
  have hRbot : dyadR ctx.Y eBotIdx = 1024 * ctx.Y := dyadR_bot ctx.Y
  have hR0 : (0 : ℝ) ≤ dyadR ctx.Y eBotIdx := by linarith
  have haS : (↑(lvAS ctx.tval (botA0 ctx)) : ℝ) = ctx.tval - botA0 ctx :=
    Real.coe_toNNReal _ (sub_nonneg.mpr (by linarith))
  have hrS : (↑(lvRS (botA0 ctx)) : ℝ) = botA0 ctx := Real.coe_toNNReal _ (le_of_lt ha0pos)
  refine ⟨haS, hrS, ?_, ?_, hL0, ?_, ha0pos, ha0t, ha0Y, hLreach⟩
  · have h := tsub_le_toNNReal_of_le (t := ctx.t) (s := botA0 ctx) (R := dyadR ctx.Y eBotIdx)
      hR0 (le_of_lt ha0pos) (by rw [ctx.htval]; exact ha0t) (by rw [hRbot]; linarith)
    rw [ctx.htval] at h
    exact h
  · rw [← NNReal.coe_le_coe, NNReal.coe_add, haS, hrS, ← ctx.htval]
    linarith
  · intro y hy z hz
    obtain ⟨hyl, hyu⟩ := Finset.mem_Icc.mp hy
    have hr1 : (ctx.i : ℝ) - (ctx.m : ℝ) ≤ (y : ℝ) := by exact_mod_cast hyl
    have hr2 : (y : ℝ) ≤ (ctx.i : ℝ) + (ctx.m : ℝ) := by exact_mod_cast hyu
    have hyabs : |(y : ℝ) - (ctx.i : ℝ)| ≤ (ctx.m : ℝ) := by
      rw [abs_le]; constructor <;> linarith
    have h1 : |(z : ℝ) - (y : ℝ)| ≤ ((reachD (botL ctx) : ℕ) : ℝ) := by exact_mod_cast hz
    have h2 := reachD_real_le hL0
    have htri := abs_sub_le (z : ℝ) (y : ℝ) (ctx.i : ℝ)
    have hmY := ctx.hmY
    change |(z : ℝ) - (ctx.i : ℝ)| ≤ dyadR ctx.Y eBotIdx
    linarith

/-- A.e. equivalence on the bottom box at scale `eBotIdx`. -/
theorem Fbot_box_iff {Ω : Type v} [MeasurableSpace Ω] (ctx : SlopeCtx) (X : Diagram Ω)
    (htpos : 0 < (ctx.t : ℝ)) (hρ : X.d = ctx.ρ)
    (hmnX : ∀ p u, X.mean p u = ctx.mn p u) :
    ∀ᵐ ω ∂X.law, (boxInput (eClocks X) (sNoise X) (closeSites ctx.i (dyadR ctx.Y eBotIdx))
        (ctx.t - (dyadR ctx.Y eBotIdx).toNNReal) ctx.t ω ∈
        botBoxFam ctx (closeSites ctx.i (dyadR ctx.Y eBotIdx))) ↔
      ω ∈ (bottomScoreBad X ctx.tval (botA0 ctx) (ctx.u 0) ctx.i ctx.m (ctx.b * ctx.Y / 4) ctx.mn ∪
        bottomDepthBad X ctx.tval (botA0 ctx) (botL ctx) ctx.i ctx.m) := by
  obtain ⟨haS, hrS, hAa, hBa, hLL, hZ, -, -, -, -⟩ := bot_hyps ctx htpos
  unfold botBoxFam
  exact bottomBox_iff hρ hmnX haS hrS hAa hBa hLL hZ

/-- Bottom probability bound at scale `eBotIdx` via `total_prob_absorb`. -/
theorem Fbot_prob_le {Ω : Type v} [MeasurableSpace Ω] (ctx : SlopeCtx) (X : Diagram Ω)
    (htpos : 0 < (ctx.t : ℝ)) (hρ : X.d = ctx.ρ)
    (hmnX : ∀ p u, X.mean p u = ctx.mn p u)
    (hu0 : 0 < ctx.u 0) (hu0' : ctx.u 0 ≤ 1 / 2)
    {CB cB : ℝ}
    (habsB : ∀ (b R q : ℝ), 0 < b → b ≤ 1 → 1 ≤ R → q ≤ 1 →
      q ≤ absM * (2 + R) ^ (absA ctx.A) *
            Real.exp (-(botRate1 * (b ^ (2 * ctx.P) * R ^ (1 - ctx.om / 2)))) +
          absM * (2 + R) ^ (absA ctx.A) *
            Real.exp (-(botRate2 * R)) →
      q ≤ CB * Real.exp (-(cB * (b ^ (2 * ctx.P) * R ^ (1 - ctx.om))))) :
    X.law.real {ω | boxInput (eClocks X) (sNoise X) (closeSites ctx.i (dyadR ctx.Y eBotIdx))
        (ctx.t - (dyadR ctx.Y eBotIdx).toNNReal) ctx.t ω ∈
        botBoxFam ctx (closeSites ctx.i (dyadR ctx.Y eBotIdx))} ≤
      CB * Real.exp (-(cB * (ctx.b ^ (2 * ctx.P) * (dyadR ctx.Y eBotIdx) ^ (1 - ctx.om)))) := by
  obtain ⟨haS, hrS, hAa, hBa, hLL, hZ, ha0pos, ha0t, ha0Y, hLreach⟩ := bot_hyps ctx htpos
  have hraw := bottomBox_tail_bound (X := X) (P := ctx.P) (l := botRawL) hρ hmnX haS hrS hAa hBa hLL hZ
    ha0pos ha0t ha0Y hu0 hu0' ctx.hmY ctx.hb ctx.hb1 ctx.hP ctx.hY1 rfl (by unfold botRawL; exact le_rfl) botRawL_pos hLreach
  have hR1 : 1 ≤ dyadR ctx.Y eBotIdx := dyadR_one_le ctx.hY1 eBotIdx
  have hY0 : (0 : ℝ) < ctx.Y := by linarith [ctx.hY1]
  have hRbot : dyadR ctx.Y eBotIdx = 1024 * ctx.Y := dyadR_bot ctx.Y
  have hom := ctx.hom
  have hYleR : ctx.Y ≤ dyadR ctx.Y eBotIdx := by rw [hRbot]; nlinarith
  -- Polynomial prefactor bound for any `0 ≤ q ≤ 12`
  have hpoly_le : ∀ q : ℝ, 0 ≤ q → q ≤ 12 →
      q * ctx.Y ≤ absM * (2 + dyadR ctx.Y eBotIdx) ^ (absA ctx.A) := by
    intro q hq0 hq12
    have hstep : q * ctx.Y ≤ 12 * ctx.Y := mul_le_mul_of_nonneg_right hq12 hY0.le
    have hRpos : (1 : ℝ) ≤ 2 + dyadR ctx.Y eBotIdx := by linarith
    have hP1 : (2 + dyadR ctx.Y eBotIdx) ≤ (2 + dyadR ctx.Y eBotIdx) ^ (absA ctx.A) := by
      have h := Real.rpow_le_rpow_of_exponent_le hRpos
        (show (1 : ℝ) ≤ absA ctx.A by unfold absA; linarith [ctx.hA])
      rwa [Real.rpow_one] at h
    have h12M : (12 : ℝ) * ctx.Y ≤ absM * (2 + dyadR ctx.Y eBotIdx) := by
      unfold absM
      have h12 : (12 : ℝ) * ctx.Y ≤ (12 : ℝ) * (2 + dyadR ctx.Y eBotIdx) :=
        mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
      have hM : (12 : ℝ) * (2 + dyadR ctx.Y eBotIdx) ≤
          absM * (2 + dyadR ctx.Y eBotIdx) :=
        mul_le_mul_of_nonneg_right (by unfold absM; norm_num) (by linarith)
      linarith
    exact le_trans hstep (le_trans h12M (mul_le_mul_of_nonneg_left hP1 (by unfold absM; norm_num)))
  have hM0 : (0 : ℝ) ≤ absM * (2 + dyadR ctx.Y eBotIdx) ^ (absA ctx.A) := by
    have hm : (0 : ℝ) < absM := by unfold absM; norm_num
    positivity
  -- Exponents
  have hRp : (dyadR ctx.Y eBotIdx) ^ (1 - ctx.om / 2) ≤ dyadR ctx.Y eBotIdx := by
    have h := Real.rpow_le_rpow_of_exponent_le hR1 (by linarith : 1 - ctx.om / 2 ≤ 1)
    rwa [Real.rpow_one] at h
  have hExp1 : botRate1 * (ctx.b ^ (2 * ctx.P) * (dyadR ctx.Y eBotIdx) ^ (1 - ctx.om / 2)) ≤
      botRawL * (ctx.b ^ (2 * ctx.P) * ctx.Y) := by
    have hstep : (botRate1 * ctx.b ^ (2 * ctx.P)) * (dyadR ctx.Y eBotIdx) ^ (1 - ctx.om / 2) ≤
        (botRate1 * ctx.b ^ (2 * ctx.P)) * (dyadR ctx.Y eBotIdx) :=
      mul_le_mul_of_nonneg_left hRp (mul_nonneg botRate1_pos.le (Real.rpow_nonneg ctx.hb.le _))
    have heq : (botRate1 * ctx.b ^ (2 * ctx.P)) * (dyadR ctx.Y eBotIdx) =
        botRawL * (ctx.b ^ (2 * ctx.P) * ctx.Y) := by
      rw [hRbot]
      unfold botRate1
      ring
    calc botRate1 * (ctx.b ^ (2 * ctx.P) * (dyadR ctx.Y eBotIdx) ^ (1 - ctx.om / 2)) =
          (botRate1 * ctx.b ^ (2 * ctx.P)) * (dyadR ctx.Y eBotIdx) ^ (1 - ctx.om / 2) := by ring
      _ ≤ (botRate1 * ctx.b ^ (2 * ctx.P)) * (dyadR ctx.Y eBotIdx) := hstep
      _ = botRawL * (ctx.b ^ (2 * ctx.P) * ctx.Y) := heq
  have hExp2 : botRate2 * dyadR ctx.Y eBotIdx ≤ (1 / 2) * botL ctx := by
    have h1 : botRate2 * dyadR ctx.Y eBotIdx = ctx.Y := by
      rw [hRbot]
      unfold botRate2
      ring
    have hLun : botL ctx = 32 * ctx.Y := rfl
    linarith
  set E1 := Real.exp (-(botRate1 * (ctx.b ^ (2 * ctx.P) * (dyadR ctx.Y eBotIdx) ^ (1 - ctx.om / 2)))) with hE1def
  set E2 := Real.exp (-(botRate2 * dyadR ctx.Y eBotIdx)) with hE2def
  have hterm1 : (2 * (3 * ctx.Y)) * (2 * Real.exp (-(botRawL * (ctx.b ^ (2 * ctx.P) * ctx.Y)))) ≤
      absM * (2 + dyadR ctx.Y eBotIdx) ^ (absA ctx.A) * E1 := by
    have hp := hpoly_le 12 (by norm_num) le_rfl
    have he : Real.exp (-(botRawL * (ctx.b ^ (2 * ctx.P) * ctx.Y))) ≤ E1 :=
      Real.exp_le_exp.mpr (neg_le_neg hExp1)
    have hmul := mul_le_mul hp he (Real.exp_pos _).le hM0
    have hL12 : (2 * (3 * ctx.Y)) * (2 * Real.exp (-(botRawL * (ctx.b ^ (2 * ctx.P) * ctx.Y)))) =
        (12 * ctx.Y) * Real.exp (-(botRawL * (ctx.b ^ (2 * ctx.P) * ctx.Y))) := by ring
    rw [hL12]
    exact hmul
  have hterm2 : (3 * ctx.Y) * (3 * Real.exp (-(1 / 2) * botL ctx)) ≤
      absM * (2 + dyadR ctx.Y eBotIdx) ^ (absA ctx.A) * E2 := by
    have hp := hpoly_le 9 (by norm_num) (by norm_num)
    have he : Real.exp (-(1 / 2) * botL ctx) ≤ E2 := Real.exp_le_exp.mpr (by linarith)
    have hmul := mul_le_mul hp he (Real.exp_pos _).le hM0
    have hL9 : (3 * ctx.Y) * (3 * Real.exp (-(1 / 2) * botL ctx)) =
        (9 * ctx.Y) * Real.exp (-(1 / 2) * botL ctx) := by ring
    rw [hL9]
    exact hmul
  have hinput : X.law.real {ω | boxInput (eClocks X) (sNoise X) (closeSites ctx.i (dyadR ctx.Y eBotIdx))
        (ctx.t - (dyadR ctx.Y eBotIdx).toNNReal) ctx.t ω ∈
        botBoxFam ctx (closeSites ctx.i (dyadR ctx.Y eBotIdx))} ≤
      absM * (2 + dyadR ctx.Y eBotIdx) ^ (absA ctx.A) * E1 +
        absM * (2 + dyadR ctx.Y eBotIdx) ^ (absA ctx.A) * E2 := hraw.trans (add_le_add hterm1 hterm2)
  exact habsB ctx.b (dyadR ctx.Y eBotIdx) _ ctx.hb ctx.hb1 hR1 measureReal_le_one hinput


end TetrominoDeposition.Mix.SlopeRange
