/-
Dyadic scale bands for the `boxInput` cover of `UniformSpatialSlope` and
`UniformSpatialSlopeOne`. With `s j = Y * D^j` and `R e = 2^e * Y`, band `e` selects
levels `j` with `Cfit * s j ≤ R e ≤ 2 * Cfit * s j` (and `s j < t`). Because `D > 4`,
the interval `[R e / (2*Cfit), R e / Cfit]` of multiplicative ratio 2 contains at most
one `s j`, so band `e` has at most one level. Every level `j` belongs to its assigned
scale `escale j`, and on `1 ≤ W` (`W = b^(2P) R^(1-om)`) the polynomial prefactor absorbs
into half the exponent; on `W ≤ 1` the sure bound `q ≤ 1` suffices.
-/

module

public import TetrominoDeposition.Mix.SlopeRange.RealAbsorb
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Classical

namespace TetrominoDeposition.Mix.SlopeRange

/-- Sticky scale `j`: `Y * D^j` (natural power on `D`). -/
def scaleS (Y D : ℝ) (j : ℕ) : ℝ := Y * D ^ j

/-- Target dyadic radius `R e = 2^e * Y` (real natural power on `2`). -/
def dyadR (Y : ℝ) (e : ℕ) : ℝ := (2 : ℝ) ^ e * Y

lemma scaleS_pos {Y D : ℝ} (hY : 0 < Y) (hD : 0 < D) (j : ℕ) : 0 < scaleS Y D j := by
  unfold scaleS; positivity

lemma scaleS_one_le {Y D : ℝ} (hY : 1 ≤ Y) (hD : 1 ≤ D) (j : ℕ) : 1 ≤ scaleS Y D j := by
  unfold scaleS
  exact one_le_mul_of_one_le_of_one_le hY (one_le_pow₀ hD)

lemma scaleS_zero (Y D : ℝ) : scaleS Y D 0 = Y := by simp [scaleS]

lemma scaleS_succ (Y D : ℝ) (j : ℕ) : scaleS Y D (j + 1) = D * scaleS Y D j := by
  unfold scaleS
  rw [pow_succ]
  ring

lemma scaleS_mono {Y D : ℝ} (hY : 0 ≤ Y) (hD : 1 ≤ D) : Monotone (scaleS Y D) := by
  intro a b hab
  unfold scaleS
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hab) hY

lemma dyadR_pos {Y : ℝ} (hY : 0 < Y) (e : ℕ) : 0 < dyadR Y e := by
  unfold dyadR; positivity

lemma dyadR_one_le {Y : ℝ} (hY : 1 ≤ Y) (e : ℕ) : 1 ≤ dyadR Y e := by
  unfold dyadR
  have h2 : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
  nlinarith

lemma dyadR_zero (Y : ℝ) : dyadR Y 0 = Y := by simp [dyadR]

lemma dyadR_succ (Y : ℝ) (e : ℕ) : dyadR Y (e + 1) = 2 * dyadR Y e := by
  unfold dyadR
  rw [pow_succ]
  ring

lemma dyadR_mono {Y : ℝ} (hY : 0 ≤ Y) : Monotone (dyadR Y) := by
  intro a b hab
  unfold dyadR
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hab) hY

lemma dyadR_Y_le {Y : ℝ} (hY : 0 ≤ Y) (e : ℕ) : Y ≤ dyadR Y e := by
  unfold dyadR
  exact le_mul_of_one_le_left hY (one_le_pow₀ (by norm_num))

lemma scaleS_unbounded {Y D Cfit : ℝ} (hY : 0 < Y) (hCfit : 0 < Cfit) (hD : 1 < D) (e : ℕ) :
    ∃ k, dyadR Y e < Cfit * scaleS Y D k := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (dyadR Y e / (Cfit * Y)) hD
  refine ⟨k, ?_⟩
  unfold scaleS
  rw [div_lt_iff₀ (by positivity)] at hk
  nlinarith

/-- First index where `R e < Cfit * s k` (so all `j < scaleJmax` satisfy `Cfit * s j ≤ R e`). -/
def scaleJmax (Cfit Y D : ℝ) (e : ℕ) (hCfit : 0 < Cfit) (hY : 1 ≤ Y) (hD : 4 < D) : ℕ :=
  Nat.find (scaleS_unbounded (zero_lt_one.trans_le hY) hCfit (lt_trans (by norm_num) hD) e)

lemma scaleJmax_lt_iff {Cfit Y D : ℝ} {e j : ℕ} (hCfit : 0 < Cfit) (hY : 1 ≤ Y) (hD : 4 < D) :
    j < scaleJmax Cfit Y D e hCfit hY hD ↔ Cfit * scaleS Y D j ≤ dyadR Y e := by
  have hex := scaleS_unbounded (zero_lt_one.trans_le hY) hCfit (lt_trans (by norm_num) hD) e
  constructor
  · intro hj
    have h := Nat.find_min hex hj
    exact le_of_not_gt h
  · intro hj
    by_contra hnot
    have hge : scaleJmax Cfit Y D e hCfit hY hD ≤ j := le_of_not_gt hnot
    have hspec : dyadR Y e < Cfit * scaleS Y D (scaleJmax Cfit Y D e hCfit hY hD) :=
      Nat.find_spec hex
    have hmono := scaleS_mono (zero_le_one.trans hY) (le_of_lt (lt_trans (by norm_num) hD)) hge
    have : Cfit * scaleS Y D (scaleJmax Cfit Y D e hCfit hY hD) ≤ Cfit * scaleS Y D j :=
      mul_le_mul_of_nonneg_left hmono hCfit.le
    linarith

/-- Dyadic scale band for level selection. -/
def scaleJband (Cfit Y D t : ℝ) (e : ℕ) (hCfit : 0 < Cfit) (hY : 1 ≤ Y) (hD : 4 < D) :
    Finset ℕ :=
  (Finset.range (scaleJmax Cfit Y D e hCfit hY hD)).filter
    fun j => dyadR Y e ≤ 2 * Cfit * scaleS Y D j ∧ scaleS Y D j < t

lemma mem_scaleJband {Cfit Y D t : ℝ} {e j : ℕ} (hCfit : 0 < Cfit) (hY : 1 ≤ Y) (hD : 4 < D) :
    j ∈ scaleJband Cfit Y D t e hCfit hY hD ↔
      Cfit * scaleS Y D j ≤ dyadR Y e ∧ dyadR Y e ≤ 2 * Cfit * scaleS Y D j ∧ scaleS Y D j < t := by
  unfold scaleJband
  rw [Finset.mem_filter, Finset.mem_range, scaleJmax_lt_iff hCfit hY hD]

lemma scaleJband_card_le_one {Cfit Y D t : ℝ} (hCfit : 0 < Cfit) (hY : 1 ≤ Y) (hD : 4 < D) (e : ℕ) :
    (scaleJband Cfit Y D t e hCfit hY hD).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro j₁ hj₁ j₂ hj₂
  obtain ⟨h1a, h1b, -⟩ := (mem_scaleJband hCfit hY hD).mp hj₁
  obtain ⟨h2a, h2b, -⟩ := (mem_scaleJband hCfit hY hD).mp hj₂
  have hs1 := scaleS_pos (zero_lt_one.trans_le hY) (lt_trans (by norm_num) hD) j₁
  have hs2 := scaleS_pos (zero_lt_one.trans_le hY) (lt_trans (by norm_num) hD) j₂
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : scaleS Y D (j₁ + 1) ≤ scaleS Y D j₂ :=
      scaleS_mono (zero_le_one.trans hY) (le_of_lt (lt_trans (by norm_num) hD)) (by omega)
    rw [scaleS_succ] at hstep
    have hmul : (4 : ℝ) * scaleS Y D j₁ ≤ D * scaleS Y D j₁ :=
      mul_le_mul_of_nonneg_right (by linarith) hs1.le
    nlinarith
  · have hstep : scaleS Y D (j₂ + 1) ≤ scaleS Y D j₁ :=
      scaleS_mono (zero_le_one.trans hY) (le_of_lt (lt_trans (by norm_num) hD)) (by omega)
    rw [scaleS_succ] at hstep
    have hmul : (4 : ℝ) * scaleS Y D j₂ ≤ D * scaleS Y D j₂ :=
      mul_le_mul_of_nonneg_right (by linarith) hs2.le
    nlinarith

/-- Assigned scale of a level `j`: smallest `e` with `Cfit * s j ≤ R e`. -/
lemma exists_mem_scaleJband {Cfit Y D t : ℝ} (hCfit : 0 < Cfit) (hCfit1 : 1 ≤ Cfit)
    (hY : 1 ≤ Y) (hD : 4 < D) {j : ℕ} (hj : scaleS Y D j < t) :
    ∃ e, j ∈ scaleJband Cfit Y D t e hCfit hY hD := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (Cfit * scaleS Y D j / Y) (by norm_num : (1 : ℝ) < 2)
  have hex : ∃ e : ℕ, Cfit * scaleS Y D j ≤ dyadR Y e := by
    refine ⟨N, ?_⟩
    unfold dyadR
    rw [div_lt_iff₀ (zero_lt_one.trans_le hY)] at hN
    exact hN.le
  refine ⟨Nat.find hex, (mem_scaleJband hCfit hY hD).mpr ⟨Nat.find_spec hex, ?_, hj⟩⟩
  have hspec : Cfit * scaleS Y D j ≤ dyadR Y (Nat.find hex) := Nat.find_spec hex
  by_cases he0 : Nat.find hex = 0
  · rw [he0, dyadR_zero] at hspec ⊢
    have hDs : scaleS Y D j = Y * D ^ j := rfl
    have h1 : Y ≤ scaleS Y D j := by
      rw [hDs]
      exact le_mul_of_one_le_right (zero_le_one.trans hY) (one_le_pow₀ (by linarith))
    have hCmul : scaleS Y D j ≤ Cfit * scaleS Y D j := by
      exact le_mul_of_one_le_left (zero_le_one.trans (scaleS_one_le hY (by linarith) j)) hCfit1
    nlinarith
  · have hpos : 0 < Nat.find hex := Nat.pos_of_ne_zero he0
    have hlt : Nat.find hex - 1 < Nat.find hex := by omega
    have hmin : ¬ Cfit * scaleS Y D j ≤ dyadR Y (Nat.find hex - 1) := Nat.find_min hex hlt
    have hlt' : dyadR Y (Nat.find hex - 1) < Cfit * scaleS Y D j := lt_of_not_ge hmin
    have e_eq : Nat.find hex = (Nat.find hex - 1) + 1 := by omega
    have hdR : dyadR Y (Nat.find hex) = 2 * dyadR Y (Nat.find hex - 1) := by
      conv_lhs => rw [e_eq]
      exact dyadR_succ Y (Nat.find hex - 1)
    rw [hdR]
    linarith

/-- One level's product identity with `D = 4^(P/om1)` (real rpow). -/
lemma levelProd_eq {P om1 c₂ b Y : ℝ} (hom1 : 0 < om1) (hb : 0 < b)
    (hY : 0 < Y) (j : ℕ) :
    Y * ((4 : ℝ) ^ (P / om1)) ^ j * (c₂ * b ^ P * (2 : ℝ) ^ (-(P * (j : ℝ)))) ^ 2 =
      c₂ ^ 2 * b ^ (2 * P) * (Y ^ om1) *
        ((Y * ((4 : ℝ) ^ (P / om1)) ^ j) ^ (1 - om1)) := by
  have hD2 : (4 : ℝ) ^ (P / om1) = (2 : ℝ) ^ (2 * P / om1) := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]; norm_num
    rw [h4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  have hprod2 : (c₂ * b ^ P * (2 : ℝ) ^ (-(P * (j : ℝ)))) ^ 2 =
      c₂ ^ 2 * b ^ (2 * P) * (2 : ℝ) ^ (-(2 * P * (j : ℝ))) := by
    rw [mul_pow (c₂ * b ^ P) ((2 : ℝ) ^ (-(P * (j : ℝ)))) 2, mul_pow c₂ (b ^ P) 2]
    have hbp : (b ^ P) ^ 2 = b ^ (2 * P) := by
      rw [pow_two, ← Real.rpow_add hb]
      congr 1
      ring
    have h2a : ((2 : ℝ) ^ (-(P * (j : ℝ)))) ^ 2 = (2 : ℝ) ^ (-(2 * P * (j : ℝ))) := by
      rw [pow_two, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    rw [hbp, h2a]
  rw [hD2, hprod2]
  have hnat1 : ((2 : ℝ) ^ (2 * P / om1)) ^ j = ((2 : ℝ) ^ (2 * P / om1)) ^ (j : ℝ) :=
    (Real.rpow_natCast _ j).symm
  rw [hnat1]
  have hpD : ((2 : ℝ) ^ (2 * P / om1)) ^ (j : ℝ) = (2 : ℝ) ^ ((2 * P / om1) * (j : ℝ)) :=
    (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) _ _).symm
  rw [hpD]
  rw [Real.mul_rpow hY.le (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hye : Y ^ om1 * Y ^ (1 - om1) = Y := by
    rw [← Real.rpow_add hY, add_sub_cancel, Real.rpow_one]
  have hexpe : (2 : ℝ) ^ (-(2 * P * (j : ℝ))) * (2 : ℝ) ^ ((2 * P / om1) * (j : ℝ)) =
      (2 : ℝ) ^ ((2 * P / om1) * (j : ℝ) * (1 - om1)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    field_simp
    ring
  calc Y * (2 : ℝ) ^ ((2 * P / om1) * (j : ℝ)) *
        (c₂ ^ 2 * b ^ (2 * P) * (2 : ℝ) ^ (-(2 * P * (j : ℝ)))) =
      c₂ ^ 2 * b ^ (2 * P) * (Y * ((2 : ℝ) ^ (-(2 * P * (j : ℝ))) *
        (2 : ℝ) ^ ((2 * P / om1) * (j : ℝ)))) := by ring
    _ = c₂ ^ 2 * b ^ (2 * P) * (Y * (2 : ℝ) ^ ((2 * P / om1) * (j : ℝ) * (1 - om1))) := by
        rw [hexpe]
    _ = c₂ ^ 2 * b ^ (2 * P) * Y ^ om1 *
          (Y ^ (1 - om1) * (2 : ℝ) ^ ((2 * P / om1) * (j : ℝ) * (1 - om1))) := by
        have hYfac : Y * (2 : ℝ) ^ ((2 * P / om1) * (j : ℝ) * (1 - om1)) =
            Y ^ om1 * (Y ^ (1 - om1) * (2 : ℝ) ^ ((2 * P / om1) * (j : ℝ) * (1 - om1))) := by
          rw [← mul_assoc, hye]
        rw [hYfac]
        ring

/-- Polynomial-times-exponential absorption on `W = b^(2P) R^(1-om)`, with `p = 2P`
free of `om`. On `W ≤ 1` the bound `q ≤ 1` is used; on `1 < W` the power of `R` is
bounded by a power of `W`. -/
theorem dyadic_absorb {P om om1 A M l : ℝ} (_hP : 0 < P) (_hom : 0 < om) (homlt : om < 1)
    (hom1 : 0 < om1) (hsub : om1 < om) (hA : 0 ≤ A) (hM : 0 < M) (hl : 0 < l) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (b R q : ℝ), 0 < b → b ≤ 1 → 1 ≤ R → q ≤ 1 →
      q ≤ M * (2 + R) ^ A * Real.exp (-(l * (b ^ (2 * P) * R ^ (1 - om1)))) →
      q ≤ C * Real.exp (-(c * (b ^ (2 * P) * R ^ (1 - om)))) := by
  have h1om : 0 < 1 - om := sub_pos.mpr homlt
  have hα : 0 < om - om1 := sub_pos.mpr hsub
  obtain ⟨C', c', hC', hc', habs⟩ := rpow_mul_exp_absorb (C_real := A / (om - om1)) (b' := l) hl
  refine ⟨M * 3 ^ A * C' + Real.exp c', c', by positivity, hc', ?_⟩
  intro b R q hb hb1 hR hq1 hbound
  set W := b ^ (2 * P) * R ^ (1 - om) with hWdef
  set x := R ^ (om - om1) with hxdef
  have hW0 : 0 ≤ W := by positivity
  have hx1 : 1 ≤ x := Real.one_le_rpow hR hα.le
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  by_cases hW1 : W ≤ 1
  · have hexp : Real.exp (-(c' * W)) ≥ Real.exp (-c') :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hprod : Real.exp c' * Real.exp (-c') = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hCge : Real.exp c' ≤ M * 3 ^ A * C' + Real.exp c' := by
      have hpos : (0 : ℝ) < M * 3 ^ A * C' := by positivity
      linarith
    calc q ≤ 1 := hq1
      _ = Real.exp c' * Real.exp (-c') := hprod.symm
      _ ≤ Real.exp c' * Real.exp (-(c' * W)) :=
          mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
      _ ≤ (M * 3 ^ A * C' + Real.exp c') * Real.exp (-(c' * W)) :=
          mul_le_mul_of_nonneg_right hCge (Real.exp_pos _).le
  · have hWgt : 1 < W := lt_of_not_ge hW1
    have hR0 : 0 < R := zero_lt_one.trans_le hR
    have hxR : x ^ (1 / (om - om1)) = R := by
      rw [hxdef, ← Real.rpow_mul hR0.le]
      rw [show (om - om1) * (1 / (om - om1)) = 1 by field_simp, Real.rpow_one]
    have h2R : 2 + R ≤ 3 * x ^ (1 / (om - om1)) := by rw [hxR]; linarith
    have h2RA : (2 + R) ^ A ≤ 3 ^ A * x ^ (A / (om - om1)) := by
      calc (2 + R) ^ A ≤ (3 * x ^ (1 / (om - om1))) ^ A :=
            Real.rpow_le_rpow (by linarith) h2R hA
        _ = 3 ^ A * x ^ (A / (om - om1)) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hx0.le]
            congr 2
            ring
    have hexp_eq : l * (b ^ (2 * P) * R ^ (1 - om1)) = l * (W * x) := by
      have hre : R ^ (1 - om) * R ^ (om - om1) = R ^ (1 - om1) := by
        rw [← Real.rpow_add hR0]
        congr 1
        ring
      rw [hWdef, hxdef]
      congr 1
      calc b ^ (2 * P) * R ^ (1 - om1) = b ^ (2 * P) * (R ^ (1 - om) * R ^ (om - om1)) := by
            rw [hre]
        _ = b ^ (2 * P) * R ^ (1 - om) * R ^ (om - om1) := by ring
    have hxW : x ≤ W * x := le_mul_of_one_le_left hx0.le hWgt.le
    have hB0 : 0 ≤ A / (om - om1) := div_nonneg hA hα.le
    have hstepA : (W * x) ^ (A / (om - om1)) ≤ (1 + W * x) ^ (A / (om - om1)) :=
      Real.rpow_le_rpow (by positivity) (by linarith) hB0
    have hstepB : x ^ (A / (om - om1)) ≤ (W * x) ^ (A / (om - om1)) :=
      Real.rpow_le_rpow hx0.le hxW hB0
    have hxp_le : x ^ (A / (om - om1)) ≤ (1 + W * x) ^ (A / (om - om1)) := hstepB.trans hstepA
    have hstep1 : q ≤ (M * 3 ^ A) * ((1 + W * x) ^ (A / (om - om1)) *
        Real.exp (-(l * (W * x)))) := by
      refine hbound.trans ?_
      calc M * (2 + R) ^ A * Real.exp (-(l * (b ^ (2 * P) * R ^ (1 - om1))))
          = M * (2 + R) ^ A * Real.exp (-(l * (W * x))) := by rw [hexp_eq]
        _ ≤ ((M * 3 ^ A) * x ^ (A / (om - om1))) * Real.exp (-(l * (W * x))) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            convert mul_le_mul_of_nonneg_left h2RA hM.le using 1; ring
        _ = (M * 3 ^ A) * (x ^ (A / (om - om1)) * Real.exp (-(l * (W * x)))) := by ring
        _ ≤ (M * 3 ^ A) * ((1 + W * x) ^ (A / (om - om1)) * Real.exp (-(l * (W * x)))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_right hxp_le (Real.exp_pos _).le
    have hstep2 := habs (W * x) (by positivity)
    have hyge : W ≤ W * x := le_mul_of_one_le_right hW0 hx1
    have hexp_fin : Real.exp (-(c' * (W * x))) ≤ Real.exp (-(c' * W)) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left hyge hc'.le
      nlinarith
    calc q ≤ (M * 3 ^ A) * ((1 + W * x) ^ (A / (om - om1)) * Real.exp (-(l * (W * x)))) := hstep1
      _ ≤ (M * 3 ^ A) * (C' * Real.exp (-(c' * (W * x)))) :=
          mul_le_mul_of_nonneg_left hstep2 (by positivity)
      _ ≤ (M * 3 ^ A) * (C' * Real.exp (-(c' * W))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_fin hC'.le) (by positivity)
      _ ≤ (M * 3 ^ A * C' + Real.exp c') * Real.exp (-(c' * W)) := by
          have hCge : M * 3 ^ A * C' ≤ M * 3 ^ A * C' + Real.exp c' :=
            le_add_of_nonneg_right (Real.exp_pos _).le
          rw [show (M * 3 ^ A) * (C' * Real.exp (-(c' * W))) =
            (M * 3 ^ A * C') * Real.exp (-(c' * W)) by ring]
          exact mul_le_mul_of_nonneg_right hCge (Real.exp_pos _).le

/-- Exponential absorption without `b`: a `(2 + R)^B exp(-(l₂ R))` bound is also bounded
by `C exp(-(c b^(2P) R^(1-om)))` for `b ≤ 1, R ≥ 1`. -/
theorem exp_absorb_R {P B M l₂ om : ℝ} (hP : 0 < P) (hB : 0 ≤ B) (hM : 0 < M) (hl₂ : 0 < l₂)
    (hom : 0 < om) (homlt : om < 1) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (b R q : ℝ), 0 < b → b ≤ 1 → 1 ≤ R →
      q ≤ M * (2 + R) ^ B * Real.exp (-(l₂ * R)) →
      q ≤ C * Real.exp (-(c * (b ^ (2 * P) * R ^ (1 - om)))) := by
  obtain ⟨C', c', hC', hc', habs⟩ := rpow_mul_exp_absorb (C_real := B) (b' := l₂) hl₂
  refine ⟨M * 2 ^ B * C', c', by positivity, hc', ?_⟩
  intro b R q hb hb1 hR hbound
  have h2R : (2 + R) ^ B ≤ 2 ^ B * (1 + R) ^ B := by
    calc (2 + R) ^ B ≤ (2 * (1 + R)) ^ B := Real.rpow_le_rpow (by linarith) (by linarith) hB
      _ = 2 ^ B * (1 + R) ^ B := Real.mul_rpow (by norm_num) (by linarith)
  have hstep : q ≤ (M * 2 ^ B * C') * Real.exp (-(c' * R)) := by
    refine hbound.trans ?_
    calc M * (2 + R) ^ B * Real.exp (-(l₂ * R))
        = M * ((2 + R) ^ B * Real.exp (-(l₂ * R))) := by ring
      _ ≤ M * (2 ^ B * ((1 + R) ^ B * Real.exp (-(l₂ * R)))) := by
          apply mul_le_mul_of_nonneg_left _ hM.le
          have hE := Real.exp_pos (-(l₂ * R))
          calc (2 + R) ^ B * Real.exp (-(l₂ * R))
              ≤ (2 ^ B * (1 + R) ^ B) * Real.exp (-(l₂ * R)) :=
                mul_le_mul_of_nonneg_right h2R hE.le
            _ = 2 ^ B * ((1 + R) ^ B * Real.exp (-(l₂ * R))) := by ring
      _ = (M * 2 ^ B) * ((1 + R) ^ B * Real.exp (-(l₂ * R))) := by ring
      _ ≤ (M * 2 ^ B) * (C' * Real.exp (-(c' * R))) :=
          mul_le_mul_of_nonneg_left (habs R (by linarith)) (by positivity)
      _ = (M * 2 ^ B * C') * Real.exp (-(c' * R)) := by ring
  refine hstep.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  have hb2P : b ^ (2 * P) ≤ 1 := Real.rpow_le_one hb.le hb1 (by linarith)
  have hRle : R ^ (1 - om) ≤ R := by
    have h := Real.rpow_le_rpow_of_exponent_le hR (by linarith : 1 - om ≤ 1)
    rwa [Real.rpow_one] at h
  have hbase : b ^ (2 * P) * R ^ (1 - om) ≤ R := by
    calc b ^ (2 * P) * R ^ (1 - om) ≤ 1 * R ^ (1 - om) :=
          mul_le_mul_of_nonneg_right hb2P (Real.rpow_nonneg (by linarith) _)
      _ ≤ 1 * R := by gcongr
      _ = R := by ring
  have hcmul := mul_le_mul_of_nonneg_left hbase hc'.le
  nlinarith

/-- Sum of two pure exponential bounds with one rate `min c₁ c₂`. -/
lemma add_exp_le {C1 c1 C2 c2 W q1 q2 : ℝ} (hC1 : 0 < C1) (_hc1 : 0 < c1) (hC2 : 0 < C2)
    (_hc2 : 0 < c2) (hW : 0 ≤ W) (h1 : q1 ≤ C1 * Real.exp (-(c1 * W)))
    (h2 : q2 ≤ C2 * Real.exp (-(c2 * W))) :
    q1 + q2 ≤ (C1 + C2) * Real.exp (-(min c1 c2 * W)) := by
  have hE1 : Real.exp (-(c1 * W)) ≤ Real.exp (-(min c1 c2 * W)) := by
    apply Real.exp_le_exp.mpr
    have := min_le_left c1 c2
    nlinarith
  have hE2 : Real.exp (-(c2 * W)) ≤ Real.exp (-(min c1 c2 * W)) := by
    apply Real.exp_le_exp.mpr
    have := min_le_right c1 c2
    nlinarith
  have h1' := mul_le_mul_of_nonneg_left hE1 hC1.le
  have h2' := mul_le_mul_of_nonneg_left hE2 hC2.le
  have heq : (C1 + C2) * Real.exp (-(min c1 c2 * W)) =
      C1 * Real.exp (-(min c1 c2 * W)) + C2 * Real.exp (-(min c1 c2 * W)) := by ring
  rw [heq]
  linarith

end TetrominoDeposition.Mix.SlopeRange
