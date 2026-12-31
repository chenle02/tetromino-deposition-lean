/-
Per-level window and site containment facts and raw probability bounds for the dyadic
cover of `UniformSpatialSlope` and `UniformSpatialSlopeOne`. All box test families are
chosen from the fraction (via `preSpaceParams` for `d`, speed and mean) before the space
and diagram.
-/

module

public import TetrominoDeposition.Mix.SlopeRange.LevelPort
public import TetrominoDeposition.Mix.SlopeRange.BottomBox
public import TetrominoDeposition.Mix.SlopeRange.AbsorbExpr
public import TetrominoDeposition.Mix.SlopeRange.MeanPreSpace
public import TetrominoDeposition.Mix.PlainSpace.Chain
public import TetrominoDeposition.Mix.CoverMotionTarget
public import TetrominoDeposition.Mix.SpatialSlopeOneTarget
public import TetrominoDeposition.Speed.StrictClauses
public import TetrominoDeposition.Cell.CoverNumbers

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Classical
set_option maxHeartbeats 800000

namespace TetrominoDeposition.Mix.SlopeRange

open Graphical TetrominoDeposition.Mix
open Ages (Diagram)
open TetrominoDeposition.Mix.PlainSpace (levelBad levelBad_tail rise_order flat_chain)
open Cell.SpatialTest (secant)

universe v

/-- Sticky `D` of the cover for loss `om` with inner exponent `om1 = om/2`. -/
def Dcov (P om : ℝ) : ℝ := (4 : ℝ) ^ (P / (om / 2))

/-- Fit constant so a level with `Cfit * s j ≤ R e` has all its test windows and
depth neighborhoods inside box `e`. -/
def CfitOf (D : ℝ) : ℝ := 100 * (D + 1)

def deltaOf (c₂ b P : ℝ) (j : ℕ) : ℝ := c₂ * b ^ P * (2 : ℝ) ^ (-(P * (j : ℝ)))

def LearlyOf (D S : ℝ) : ℝ := 24 * (D * S + 1)

lemma Dcov_gt_four {P om : ℝ} (hP : 1 ≤ P) (hom : 0 < om) (homlt : om < 1) :
    4 < Dcov P om := by
  have hfrac : (1 : ℝ) < P / (om / 2) := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < om / 2)]
    linarith
  have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 4) hfrac
  rw [Real.rpow_one] at h
  exact h

lemma Cfit_pos {D : ℝ} (hD : 0 < D) : 0 < CfitOf D := by unfold CfitOf; linarith

lemma Cfit_one_le {D : ℝ} (hD : 4 < D) : 1 ≤ CfitOf D := by unfold CfitOf; linarith

lemma Learly_pos {D S : ℝ} (hD : 0 < D) (hS : 0 ≤ S) : 0 < LearlyOf D S := by
  unfold LearlyOf; positivity

lemma Learly_reach {D S T : ℝ} (hD0 : 0 ≤ D) (hS : 0 ≤ S) (hTD : T ≤ D * S) :
    12 * (1 + (T - S)) ≤ LearlyOf D S := by
  have hDS0 : (0 : ℝ) ≤ D * S := mul_nonneg hD0 hS
  unfold LearlyOf
  linarith

lemma deltaOf_pos {c₂ b P : ℝ} (hc₂ : 0 < c₂) (hb : 0 < b) (j : ℕ) : 0 < deltaOf c₂ b P j := by
  unfold deltaOf
  have hbP : 0 < b ^ P := Real.rpow_pos_of_pos hb _
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(P * (j : ℝ))) := Real.rpow_pos_of_pos (by norm_num) _
  positivity

lemma deltaOf_le_one {c₂ b P : ℝ} (hc₂ : 0 < c₂) (hc₂1 : c₂ ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1)
    (hP : 0 < P) (j : ℕ) : deltaOf c₂ b P j ≤ 1 := by
  unfold deltaOf
  have hbP : b ^ P ≤ 1 := Real.rpow_le_one hb.le hb1 (by linarith)
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(P * (j : ℝ))) ∧
      (2 : ℝ) ^ (-(P * (j : ℝ))) ≤ 1 :=
    ⟨Real.rpow_pos_of_pos (by norm_num) _, Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (by have : (0 : ℝ) ≤ P * (j : ℝ) := by positivity
          linarith)⟩
  have h1 : c₂ * b ^ P ≤ 1 :=
    (mul_le_of_le_one_right hc₂.le hbP).trans (by simpa using hc₂1)
  exact (mul_le_of_le_one_right (by positivity) h2.2).trans h1

lemma reachD_real_le {L : ℝ} (hL : 0 ≤ L) : ((reachD L : ℕ) : ℝ) ≤ L + 1 := by
  unfold reachD
  push_cast
  linarith [Nat.floor_le hL]

lemma tsub_le_toNNReal_of_le {t : Graphical.Time} {s R : ℝ} (hR : 0 ≤ R) (_hs : 0 ≤ s)
    (hts : s ≤ (t : ℝ)) (hsR : s ≤ R) :
    t - R.toNNReal ≤ ((t : ℝ) - s).toNNReal := by
  rw [tsub_le_iff_right, ← NNReal.coe_le_coe]
  rw [NNReal.coe_add, Real.coe_toNNReal ((t : ℝ) - s) (sub_nonneg.mpr hts),
    Real.coe_toNNReal R hR]
  linarith

/-- `d`, `speed` and `mean` functions at fraction `α` from a reference diagram, fixed
before any diagram `X` of fraction `α` is quantified over. -/
theorem preSpaceParams (α : unitInterval) (hα : 0 < (α : ℝ)) :
    ∃ (ρ : ℝ) (sp : ℝ → ℝ) (mn : ℝ → ℝ → ℝ),
      (∀ (S : Type v) [MeasurableSpace S] (X : Diagram S), X.α = α → X.d = ρ) ∧
      (∀ (S : Type v) [MeasurableSpace S] (X : Diagram S), X.α = α → X.speed = sp) ∧
      (∀ (S : Type v) [MeasurableSpace S] (X : Diagram S), X.α = α → ∀ p u, X.mean p u = mn p u) := by
  obtain ⟨Ω₀, _, Q, _, M₀, D₀, g₀⟩ := Cell.bits_exist.{v} α
  let X₀ : Diagram Ω₀ := ⟨α, hα, Q, inferInstance, M₀, D₀, g₀⟩
  have hX₀α : X₀.α = α := rfl
  refine ⟨X₀.d, X₀.speed, fun p u => X₀.mean p u, ?_, ?_, ?_⟩
  · intro S _ X hXα
    unfold Diagram.d
    rw [hXα]
  · intro S _ X hXα
    exact speed_eq_of_alpha_eq (hXα.trans hX₀α.symm)
  · intro S _ X hXα p u
    exact mean_eq_of_alpha_eq (hXα.trans hX₀α.symm) p u


/-- Sticky chain age `min tval s_j`. -/
def chainAge (tval Y D : ℝ) (j : ℕ) : ℝ := min tval (scaleS Y D j)

lemma chainAge_le_t (tval Y D : ℝ) (j : ℕ) : chainAge tval Y D j ≤ tval := min_le_left _ _
lemma chainAge_le_s (tval Y D : ℝ) (j : ℕ) : chainAge tval Y D j ≤ scaleS Y D j := min_le_right _ _

lemma chainAge_eq_of_lt {tval Y D : ℝ} {j : ℕ} (h : scaleS Y D j < tval) :
    chainAge tval Y D j = scaleS Y D j := min_eq_right h.le

def lvAS (tval S : ℝ) : Graphical.Time := (tval - S).toNNReal
def lvRS (S : ℝ) : Graphical.Time := S.toNNReal
def lvAT (tval T : ℝ) : Graphical.Time := (tval - T).toNNReal
def lvRE (S T : ℝ) : Graphical.Time := (T - S).toNNReal

/-- The `boxInput` test family for `levelBad` at bond `bond` plus its early depth tests. -/
def lvFamily (ρ : ℝ) (Z : Set ℤ) (D tval S T : ℝ) (bond : ℤ) (w β z : ℝ) (Δ : ℝ)
    (sp : ℝ → ℝ) (mn : ℝ → ℝ → ℝ) : Set (Z → Graphical.Time → ℕ × ℝ) :=
  levelBoxFamily ρ Z (lvAS tval S) (lvRS S) (lvAT tval T) (lvRE S T) S T bond w β z (S * Δ / 16)
    sp mn (LearlyOf D S)

lemma lvFamily_measurable (ρ : ℝ) (Z : Set ℤ) (D tval S T : ℝ) (bond : ℤ) (w β z : ℝ) (Δ : ℝ)
    (sp : ℝ → ℝ) (mn : ℝ → ℝ → ℝ) :
    MeasurableSet (lvFamily ρ Z D tval S T bond w β z Δ sp mn) := by
  unfold lvFamily
  apply levelBoxFamily_measurable

private lemma lv_hyps {D Y S T R tval : ℝ} {t : Graphical.Time} {m : ℕ} {i bond : ℤ}
    (hD4 : 4 < D) (hS1 : 1 ≤ S) (hST : S ≤ T) (hTt : T ≤ tval)
    (hTD : T ≤ D * S) (hmY : (m : ℝ) ≤ Y) (hYS : Y ≤ S) (hfit : CfitOf D * S ≤ R)
    (hbondR : |(bond : ℝ) - (i : ℝ)| ≤ (m : ℝ)) (htval : (t : ℝ) = tval) :
    (↑(lvAS tval S) : ℝ) = tval - S ∧ (↑(lvRS S) : ℝ) = S ∧
      (↑(lvAT tval T) : ℝ) = tval - T ∧ (↑(lvRE S T) : ℝ) = T - S ∧
      (t - R.toNNReal) ≤ lvAS tval S ∧ (t - R.toNNReal) ≤ lvAT tval T ∧
      lvAS tval S + lvRS S ≤ t ∧ lvAT tval T + lvRE S T ≤ t ∧
      0 ≤ 24 * S ∧ 0 ≤ LearlyOf D S ∧
      (∀ j ∈ ({bond, bond + 1} : Finset ℤ), ∀ z : ℤ,
        |z - j| ≤ ((reachD (24 * S) : ℕ) : ℤ) → z ∈ closeSites i R) ∧
      (∀ y ∈ Finset.Icc (bond - ⌊24 * S + 1⌋) (bond + ⌊24 * S + 1⌋), ∀ z : ℤ,
        |z - y| ≤ ((reachD (LearlyOf D S) : ℕ) : ℤ) → z ∈ closeSites i R) := by
  subst tval
  have hS0 : (0 : ℝ) < S := lt_of_lt_of_le zero_lt_one hS1
  have hC1 : (1 : ℝ) ≤ CfitOf D := Cfit_one_le hD4
  have hS_R : S ≤ R := le_trans (le_mul_of_one_le_left hS0.le hC1) hfit
  have hDleC : D ≤ CfitOf D := by unfold CfitOf; linarith
  have hT_R : T ≤ R := by
    refine le_trans (le_trans hTD ?_) hfit
    exact mul_le_mul_of_nonneg_right hDleC hS0.le
  have hR0 : (0 : ℝ) ≤ R := le_trans (by positivity) hfit
  have hT0 : (0 : ℝ) ≤ T := hS0.le.trans hST
  have hL0 : (0 : ℝ) ≤ LearlyOf D S := (Learly_pos (by linarith) hS0.le).le
  rw [show CfitOf D * S = 100 * (D * S) + 100 * S from by unfold CfitOf; ring] at hfit
  have haS : (↑(lvAS ((t : ℝ)) S) : ℝ) = (t : ℝ) - S :=
    Real.coe_toNNReal _ (sub_nonneg.mpr (by linarith))
  have hrS : (↑(lvRS S) : ℝ) = S := Real.coe_toNNReal _ hS0.le
  have haT : (↑(lvAT ((t : ℝ)) T) : ℝ) = (t : ℝ) - T :=
    Real.coe_toNNReal _ (sub_nonneg.mpr hTt)
  have hrE : (↑(lvRE S T) : ℝ) = T - S := Real.coe_toNNReal _ (sub_nonneg.mpr hST)
  refine ⟨haS, hrS, haT, hrE,
    tsub_le_toNNReal_of_le hR0 hS0.le (by linarith) hS_R,
    tsub_le_toNNReal_of_le hR0 hT0 (by linarith) hT_R, ?_, ?_, by linarith, hL0, ?_, ?_⟩
  · rw [← NNReal.coe_le_coe, NNReal.coe_add, haS, hrS]; linarith
  · rw [← NNReal.coe_le_coe, NNReal.coe_add, haT, hrE]; linarith
  · intro j hj z hz
    have h1 : |(z : ℝ) - (j : ℝ)| ≤ ((reachD (24 * S) : ℕ) : ℝ) := by exact_mod_cast hz
    have h2 := reachD_real_le (show (0 : ℝ) ≤ 24 * S by linarith)
    have hjabs : |(j : ℝ) - (i : ℝ)| ≤ (m : ℝ) + 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rw [abs_le] at hbondR ⊢
      rcases hj with rfl | rfl
      · constructor <;> linarith
      · push_cast; constructor <;> linarith
    have htri := abs_sub_le (z : ℝ) (j : ℝ) (i : ℝ)
    change |(z : ℝ) - (i : ℝ)| ≤ R
    linarith
  · intro y hy z hz
    have h1 : |(z : ℝ) - (y : ℝ)| ≤ ((reachD (LearlyOf D S) : ℕ) : ℝ) := by exact_mod_cast hz
    have h2 := reachD_real_le hL0
    obtain ⟨hyl, hyu⟩ := Finset.mem_Icc.mp hy
    have hyabs_int : |y - bond| ≤ ⌊24 * S + 1⌋ := by rw [abs_le]; omega
    have hyabs_r : |(y : ℝ) - (bond : ℝ)| ≤ (⌊24 * S + 1⌋ : ℝ) := by exact_mod_cast hyabs_int
    have hfloor := Int.floor_le (24 * S + 1)
    have hyb : |(y : ℝ) - (bond : ℝ)| ≤ 24 * S + 1 := by linarith
    have hLun : LearlyOf D S = 24 * (D * S + 1) := rfl
    have htri1 := abs_sub_le (z : ℝ) (y : ℝ) (bond : ℝ)
    have htri2 := abs_sub_le (z : ℝ) (bond : ℝ) (i : ℝ)
    change |(z : ℝ) - (i : ℝ)| ≤ R
    have hmY' : (m : ℝ) ≤ Y := hmY
    linarith

theorem lvFamily_box_iff {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
    {ρ : ℝ} {D tval S T R : ℝ} {m : ℕ} {t : Graphical.Time} {i bond : ℤ} {w β z Δ : ℝ}
    {sp : ℝ → ℝ} {mn : ℝ → ℝ → ℝ}
    (hρ : X.d = ρ) (hspX : X.speed = sp) (hmnX : ∀ p u, X.mean p u = mn p u)
    (hD4 : 4 < D) (hS1 : 1 ≤ S) (hST : S < T) (hTt : T ≤ tval)
    (hTD : T ≤ D * S) (hmY : (m : ℝ) ≤ Y) (hYS : Y ≤ S) (hfit : CfitOf D * S ≤ R)
    (hbondR : |(bond : ℝ) - (i : ℝ)| ≤ (m : ℝ)) (htval : (t : ℝ) = tval) :
    ∀ᵐ ω ∂X.law, boxInput (eClocks X) (sNoise X) (closeSites i R) (t - R.toNNReal) t ω ∈
        lvFamily ρ (closeSites i R) D tval S T bond w β z Δ sp mn ↔
      ω ∈ (levelBad X tval S T bond w β z (S * Δ / 16) ∪
        ⋃ y ∈ Finset.Icc (bond - ⌊24 * S + 1⌋) (bond + ⌊24 * S + 1⌋),
          {ω | ∃ x q, X.HasScore (tval - T) (T - S) 0 x y ω q ∧ LearlyOf D S < |(x : ℝ) - y|}) := by
  obtain ⟨haS, hrS, haT, hrE, hAaS, hAaT, hBaS, hBaT, hL24, hLL, hZf, hZe⟩ :=
    lv_hyps hD4 hS1 hST.le hTt hTD hmY hYS hfit hbondR htval
  have hS1_pos : (0 : ℝ) ≤ S := le_trans zero_le_one hS1
  exact levelBox_iff (X := X) (t := tval) (S := S) (T := T) (L := LearlyOf D S)
    (i := bond) (w := w) (β := β) (z := z) (ε := S * Δ / 16)
    hρ hspX hmnX haS hrS haT hrE hAaS hAaT hBaS hBaT hS1_pos hTt hST.le hL24 hLL hZf hZe

theorem lvFamily_tail_of {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
    {ρ : ℝ} {D tval S T R Dp : ℝ} {m : ℕ} {t : Graphical.Time} {i bond : ℤ}
    {w β z Δ : ℝ} {sp : ℝ → ℝ} {mn : ℝ → ℝ → ℝ} {A c : ℝ}
    (hρ : X.d = ρ) (hspX : X.speed = sp) (hmnX : ∀ p u, X.mean p u = mn p u)
    (hD4 : 4 < D) (hS1 : 1 ≤ S) (hST : S < T) (hTt : T ≤ tval)
    (hTD : T ≤ D * S) (hmY : (m : ℝ) ≤ Y) (hYS : Y ≤ S) (hfit : CfitOf D * S ≤ R)
    (hbondR : |(bond : ℝ) - (i : ℝ)| ≤ (m : ℝ)) (htval : (t : ℝ) = tval)
    (hBadTail : X.law.real (levelBad X tval S T bond w β z (S * Δ / 16)) ≤
      400 * (2 + S) ^ A * Real.exp (-(c * (S * Δ ^ 2 / Dp)))) :
    X.law.real {ω | boxInput (eClocks X) (sNoise X) (closeSites i R) (t - R.toNNReal) t ω ∈
        lvFamily ρ (closeSites i R) D tval S T bond w β z Δ sp mn} ≤
      400 * (2 + S) ^ A * Real.exp (-(c * (S * Δ ^ 2 / Dp))) +
        (48 * S + 3) * (3 * Real.exp (-(1 / 2) * LearlyOf D S)) := by
  obtain ⟨haS, hrS, haT, hrE, hAaS, hAaT, hBaS, hBaT, hL24, hLL, hZf, hZe⟩ :=
    lv_hyps hD4 hS1 hST.le hTt hTD hmY hYS hfit hbondR htval
  have hS1_pos : (0 : ℝ) ≤ S := le_trans zero_le_one hS1
  exact levelBox_tail_bound (X := X) (t := tval) (S := S) (T := T) (Dp := Dp)
    (L := LearlyOf D S) (i := bond) (w := w) (β := β) (z := z) (Δ := Δ) (A := A) (c := c)
    hρ hspX hmnX haS hrS haT hrE hAaS hAaT hBaS hBaT
    hS1_pos hTt hST.le hL24 hLL hZf hZe hBadTail (Learly_reach (le_trans (by norm_num : (0:ℝ) ≤ 4) hD4.le) hS1_pos hTD)

end TetrominoDeposition.Mix.SlopeRange
