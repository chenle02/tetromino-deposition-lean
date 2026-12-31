/-
Raw two-term probability bound for one level box family in common polynomial/exponential
shape, ready for finite union bounds over dyadic bands and absorption by
`total_prob_absorb`.
-/

module

public import TetrominoDeposition.Mix.SlopeRange.LevelScaleBounds

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Classical
set_option maxHeartbeats 800000

namespace TetrominoDeposition.Mix.SlopeRange

open Graphical TetrominoDeposition.Mix
open Ages (Diagram)
open TetrominoDeposition.Mix.PlainSpace (levelBad levelBad_tail)
open Cell.SpatialTest (secant)

universe v

/-- Level exponent rate `l` for `b^(2P) R^(1-om1)`. -/
def rateL (_P om D c_lvl c₂ : ℝ) : ℝ :=
  c_lvl * c₂ ^ 2 / (D * (2 * CfitOf D) ^ (1 - om / 2))

/-- Extra early-depth linear rate `l₂` in `R`. -/
def rateL2 (D : ℝ) : ℝ := 6 / CfitOf D

lemma rateL_pos {P om D c_lvl c₂ : ℝ} (_hP : 1 ≤ P) (hom : 0 < om) (homlt : om < 1)
    (hD4 : 4 < D) (hc_lvl : 0 < c_lvl) (hc₂ : 0 < c₂) : 0 < rateL P om D c_lvl c₂ := by
  have hK : (0 : ℝ) < (2 * CfitOf D) ^ (1 - om / 2) := by
    apply Real.rpow_pos_of_pos
    have := Cfit_pos (by linarith : (0 : ℝ) < D)
    unfold CfitOf at *
    positivity
  unfold rateL
  positivity

lemma rateL2_pos {D : ℝ} (hD : 0 < D) : 0 < rateL2 D := by
  unfold rateL2
  have hC := Cfit_pos hD
  positivity

/-- Per-level raw bound for `lvFamily` at any slopes `w β z` satisfying the level bounds.
Returns the two terms in common polynomial-exponential shape with constants free of
`α, b, Y, R` (for fixed `P, om, c₂, c_lvl, A`). -/
theorem lvBox_raw_bound {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
    {P c₂ c_lvl A om Y b R D tval : ℝ} {t : Graphical.Time} {m : ℕ} {i bond : ℤ}
    {w β z : ℝ} {sp : ℝ → ℝ} {mn : ℝ → ℝ → ℝ} {ρ : ℝ} {j : ℕ}
    (hP : 1 ≤ P) (hom : 0 < om) (homlt : om < 1) (hD4 : 4 < D)
    (hD : D = (4 : ℝ) ^ (P / (om / 2)))
    (hc₂ : 0 < c₂) (hc₂1 : c₂ ≤ 1) (hc_lvl : 0 < c_lvl)
    (hA : 1 ≤ A) (hb : 0 < b) (hb1 : b ≤ 1) (hY1 : 1 ≤ Y)
    (hmY : (m : ℝ) ≤ Y) (hbondR : |(bond : ℝ) - (i : ℝ)| ≤ (m : ℝ))
    (hρ : X.d = ρ) (hspX : X.speed = sp) (hmnX : ∀ p u, X.mean p u = mn p u)
    (hfit : CfitOf D * scaleS Y D j ≤ R)
    (hRband : R ≤ 2 * CfitOf D * scaleS Y D j)
    (hst : scaleS Y D j < tval) (htval : (t : ℝ) = tval)
    (_hw : -(1 / 2) ≤ w) (_hwβ : w < β) (_hβz : β < z) (_hz : z ≤ 1 / 2)
    (hBadTail : X.law.real (levelBad X tval (scaleS Y D j) (chainAge tval Y D (j + 1))
        bond w β z (scaleS Y D j * deltaOf c₂ b P j / 16)) ≤
      400 * (2 + scaleS Y D j) ^ A *
        Real.exp (-(c_lvl * (scaleS Y D j * (deltaOf c₂ b P j) ^ 2 / D)))) :
    X.law.real {ω | boxInput (eClocks X) (sNoise X) (closeSites i R) (t - R.toNNReal) t ω ∈
        lvFamily ρ (closeSites i R) D tval (scaleS Y D j) (chainAge tval Y D (j + 1))
          bond w β z (deltaOf c₂ b P j) sp mn} ≤
      10000 * (2 + R) ^ (A + 1) *
          Real.exp (-(rateL P om D c_lvl c₂ * (b ^ (2 * P) * R ^ (1 - om / 2)))) +
        10000 * (2 + R) ^ (A + 1) * Real.exp (-(rateL2 D * R)) := by
  set S := scaleS Y D j with hSdef
  set T := chainAge tval Y D (j + 1) with hTdef
  set d := deltaOf c₂ b P j with hddef
  set L := LearlyOf D S with hLdef
  set K := (2 * CfitOf D) ^ (1 - om / 2) with hKdef
  set l := rateL P om D c_lvl c₂ with hldef
  set l₂ := rateL2 D with hl₂def
  have hY0 : 0 < Y := zero_lt_one.trans_le hY1
  have hD0 : 0 < D := by linarith
  have hD1 : 1 ≤ D := by linarith
  have hom1 : 0 < om / 2 := by linarith
  have hS1 : 1 ≤ S := scaleS_one_le hY1 hD1 j
  have hS0 : 0 < S := zero_lt_one.trans_le hS1
  have hC1 : (1 : ℝ) ≤ CfitOf D := Cfit_one_le hD4
  have hC0 : 0 < CfitOf D := Cfit_pos hD0
  have hS_R : S ≤ R := le_trans (le_mul_of_one_le_left hS0.le hC1) hfit
  have hR1 : (1 : ℝ) ≤ R := le_trans (one_le_mul_of_one_le_of_one_le hC1 hS1) hfit
  have hTt : T ≤ tval := chainAge_le_t tval Y D (j + 1)
  have hss : scaleS Y D (j + 1) = D * S := scaleS_succ Y D j
  have hST : S < T := by
    have hTmin : T = min tval (scaleS Y D (j + 1)) := rfl
    rw [hTmin, hss]
    refine lt_min hst ?_
    have hmul := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ D by linarith) hS0.le
    nlinarith
  have hTD : T ≤ D * S := by
    calc T ≤ scaleS Y D (j + 1) := chainAge_le_s tval Y D (j + 1)
      _ = D * S := hss
  have hYS : Y ≤ S := by
    calc Y = scaleS Y D 0 := (scaleS_zero Y D).symm
      _ ≤ scaleS Y D j := scaleS_mono hY0.le hD1 (Nat.zero_le j)
  have hd0 : 0 < d := deltaOf_pos hc₂ hb j
  have hd1 : d ≤ 1 := deltaOf_le_one hc₂ hc₂1 hb hb1 (by linarith) j
  have hLpos : 0 < L := Learly_pos hD0 hS0.le
  have hBadTail' : X.law.real (levelBad X tval S T bond w β z (S * d / 16)) ≤
      400 * (2 + S) ^ A * Real.exp (-(c_lvl * (S * d ^ 2 / D))) := hBadTail
  have hraw := lvFamily_tail_of (X := X) (Dp := D) hρ hspX hmnX hD4 hS1 hST hTt hTD
    hmY hYS hfit hbondR htval hBadTail'
  -- LevelProd identity
  have hprod : S * d ^ 2 =
      c₂ ^ 2 * b ^ (2 * P) * (Y ^ (om / 2)) * (S ^ (1 - om / 2)) := by
    have hp0 := levelProd_eq (P := P) (om1 := om / 2) (c₂ := c₂) (b := b) (Y := Y)
      hom1 hb hY0 j
    rw [← hD] at hp0
    exact hp0
  have hK0 : 0 < K := by
    rw [hKdef]
    apply Real.rpow_pos_of_pos
    linarith
  have hK1 : (1 : ℝ) ≤ K := by
    rw [hKdef]
    apply Real.one_le_rpow
    · linarith
    · linarith
  have hRp : R ^ (1 - om / 2) ≤ K * S ^ (1 - om / 2) := by
    calc R ^ (1 - om / 2) ≤ (2 * CfitOf D * S) ^ (1 - om / 2) :=
          Real.rpow_le_rpow (by linarith) hRband (by linarith)
      _ = K * S ^ (1 - om / 2) := by
          rw [Real.mul_rpow (by positivity) hS0.le]
  have hYpow : (1 : ℝ) ≤ Y ^ (om / 2) := Real.one_le_rpow hY1 hom1.le
  have hSfac : b ^ (2 * P) * S ^ (1 - om / 2) * c₂ ^ 2 ≤ S * d ^ 2 := by
    have hchain : c₂ ^ 2 * b ^ (2 * P) * S ^ (1 - om / 2) ≤ S * d ^ 2 := by
      calc c₂ ^ 2 * b ^ (2 * P) * S ^ (1 - om / 2) ≤
            (c₂ ^ 2 * b ^ (2 * P) * S ^ (1 - om / 2)) * Y ^ (om / 2) :=
            le_mul_of_one_le_right (by positivity) hYpow
        _ = c₂ ^ 2 * b ^ (2 * P) * Y ^ (om / 2) * S ^ (1 - om / 2) := by ring
        _ = S * d ^ 2 := hprod.symm
    nlinarith [hchain]
  have hrateL : l = c_lvl * c₂ ^ 2 / (D * K) := by
    rw [hldef, rateL]
  have hl0 : 0 < l := rateL_pos hP hom homlt hD4 hc_lvl hc₂
  have hcan : l * K = c_lvl * c₂ ^ 2 / D := by
    rw [hrateL]
    field_simp
  have hexpW : b ^ (2 * P) * R ^ (1 - om / 2) ≤ K * (b ^ (2 * P) * S ^ (1 - om / 2)) := by
    calc b ^ (2 * P) * R ^ (1 - om / 2) ≤ b ^ (2 * P) * (K * S ^ (1 - om / 2)) :=
          mul_le_mul_of_nonneg_left hRp (Real.rpow_pos_of_pos hb _).le
      _ = K * (b ^ (2 * P) * S ^ (1 - om / 2)) := by ring
  have hExp1 : l * (b ^ (2 * P) * R ^ (1 - om / 2)) ≤ c_lvl * (S * d ^ 2 / D) := by
    calc l * (b ^ (2 * P) * R ^ (1 - om / 2)) ≤ l * (K * (b ^ (2 * P) * S ^ (1 - om / 2))) :=
          mul_le_mul_of_nonneg_left hexpW hl0.le
      _ = (l * K) * (b ^ (2 * P) * S ^ (1 - om / 2)) := by ring
      _ = (c_lvl * c₂ ^ 2 / D) * (b ^ (2 * P) * S ^ (1 - om / 2)) := by rw [hcan]
      _ = (c_lvl / D) * (b ^ (2 * P) * S ^ (1 - om / 2) * c₂ ^ 2) := by ring
      _ ≤ (c_lvl / D) * (S * d ^ 2) :=
          mul_le_mul_of_nonneg_left hSfac (by positivity)
      _ = c_lvl * (S * d ^ 2 / D) := by ring
  have hl₂0 : 0 < l₂ := rateL2_pos hD0
  have hLR : l₂ * R ≤ 12 * S := by
    rw [hl₂def, rateL2, div_mul_eq_mul_div, div_le_iff₀ hC0]
    calc 6 * R ≤ 6 * (2 * CfitOf D * S) := mul_le_mul_of_nonneg_left hRband (by norm_num)
      _ = 12 * S * CfitOf D := by ring
  have hLge : 12 * S ≤ (1 / 2) * L := by
    have hLeq : L = 24 * (D * S + 1) := rfl
    have hDS : S ≤ D * S := by
      have := mul_le_mul_of_nonneg_right hD1 hS0.le
      nlinarith [this]
    linarith
  have hexp_d : Real.exp (-(1 / 2) * L) ≤ Real.exp (-(l₂ * R)) := by
    apply Real.exp_le_exp.mpr
    linarith
  have h2R : (1 : ℝ) ≤ 2 + R := by linarith
  have hA0 : (0 : ℝ) ≤ A := by linarith
  have hPowA : (2 + S) ^ A ≤ (2 + R) ^ (A + 1) := by
    calc (2 + S) ^ A ≤ (2 + R) ^ A := Real.rpow_le_rpow (by linarith) (by linarith) hA0
      _ ≤ (2 + R) ^ (A + 1) := Real.rpow_le_rpow_of_exponent_le h2R (by linarith)
  have hPow1 : (2 + R) ≤ (2 + R) ^ (A + 1) := by
    have h := Real.rpow_le_rpow_of_exponent_le h2R (show (1 : ℝ) ≤ A + 1 by linarith)
    rwa [Real.rpow_one] at h
  have hT1 : 400 * (2 + S) ^ A * Real.exp (-(c_lvl * (S * d ^ 2 / D))) ≤
      10000 * (2 + R) ^ (A + 1) *
        Real.exp (-(l * (b ^ (2 * P) * R ^ (1 - om / 2)))) := by
    have hPowA' : (2 + S) ^ A ≤ (2 + R) ^ A :=
      Real.rpow_le_rpow (by linarith) (by linarith) hA0
    have hp : (400 : ℝ) * (2 + S) ^ A ≤ 10000 * (2 + R) ^ (A + 1) := by
      calc (400 : ℝ) * (2 + S) ^ A ≤ 400 * (2 + R) ^ A :=
            mul_le_mul_of_nonneg_left hPowA' (by norm_num)
        _ ≤ 10000 * (2 + R) ^ A :=
            mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg (by linarith) _)
        _ ≤ 10000 * (2 + R) ^ (A + 1) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h2R (by linarith))
              (by norm_num)
    exact mul_le_mul hp (Real.exp_le_exp.mpr (neg_le_neg hExp1)) (Real.exp_pos _).le (by positivity)
  have hT2 : (48 * S + 3) * (3 * Real.exp (-(1 / 2) * L)) ≤
      10000 * (2 + R) ^ (A + 1) * Real.exp (-(l₂ * R)) := by
    have hp : (48 * S + 3) * 3 ≤ 10000 * (2 + R) ^ (A + 1) := by
      have h1 : (48 * S + 3) * 3 ≤ 10000 * (2 + R) := by nlinarith [hS_R]
      have h2 := mul_le_mul_of_nonneg_left hPow1 (by norm_num : (0 : ℝ) ≤ 10000)
      nlinarith [h1, h2]
    have hE := Real.exp_le_exp.mpr (by linarith : -(1 / 2) * L ≤ -(l₂ * R))
    have hmain := mul_le_mul hp hE (Real.exp_pos _).le (by positivity : (0 : ℝ) ≤ 10000 * (2 + R) ^ (A + 1))
    calc (48 * S + 3) * (3 * Real.exp (-(1 / 2) * L)) =
          ((48 * S + 3) * 3) * Real.exp (-(1 / 2) * L) := by ring
      _ ≤ _ := hmain
  exact hraw.trans (add_le_add hT1 hT2)

end TetrominoDeposition.Mix.SlopeRange
