/-
Le Chen. Two-case deterministic arithmetic contradiction for the lower power ratio. Case 1:
all group output sites lie inside the shortfall band; case 2: one lies outside. Book, Chapter
15.
-/
module

public import TetrominoDeposition.Cell.PhysicalScaleRatioStop

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.Cell.PhysicalScaleRatio
lemma case1_false {B ML δ η eps MpP Ms kR D absx0 absxK X0 : ℝ}
    (hB : 0 < B) (heps0 : 0 ≤ eps) (hepsη : eps ≤ η) (heps4 : eps ≤ 1 / 4)
    (hD : 0 ≤ D) (hxK : 0 ≤ absxK) (hx0 : absx0 ≤ absxK + D)
    (hlow : -(ML * B) ≤ X0)
    (hup : X0 ≤ (MpP + Ms) * B - kR * δ * B + eps * absx0 / B -
      η * D / B - absxK / (4 * B))
    (hK : MpP + Ms - kR * δ < -ML) : False := by
  have hnum : eps * absx0 - η * D - absxK / 4 ≤ 0 := by
    have h1 := mul_le_mul_of_nonneg_left hx0 heps0
    rw [mul_add] at h1
    have h2 := mul_le_mul_of_nonneg_right hepsη hD
    have h3 := mul_le_mul_of_nonneg_right heps4 hxK
    linarith
  have hEeq : eps * absx0 / B - η * D / B - absxK / (4 * B) =
      (eps * absx0 - η * D - absxK / 4) / B := by
    field_simp
  have hE : eps * absx0 / B - η * D / B - absxK / (4 * B) ≤ 0 := by
    rw [hEeq]
    exact div_nonpos_of_nonpos_of_nonneg hnum hB.le
  have hKB : (MpP + Ms - kR * δ) * B < (-ML) * B := mul_lt_mul_of_pos_right hK hB
  nlinarith [hup, hlow, hE, hKB]

lemma case2_false {B ML eps Mp MpP Ms kR A Y Z D absxK absx0 X0 : ℝ}
    (hB : 0 < B) (hkR : 0 < kR) (heps0 : 0 ≤ eps) (hcpos : 0 < 1 / 4 - 2 * eps)
    (hD : 0 ≤ D) (hZeq : Z = absxK + D) (hZgt : A * B ^ 2 < Z)
    (hY : Y ≤ kR * Z) (hx0 : absx0 ≤ Z)
    (hlow : -(ML * B) ≤ X0)
    (hup : X0 ≤ (MpP + Ms) * B + kR * Mp * B + eps * Y / (kR * B) +
      eps * absx0 / B - D / (2 * B) - absxK / (4 * B))
    (hA : MpP + Ms + kR * Mp - (1 / 4 - 2 * eps) * A < -ML) : False := by
  have hY' : eps * Y / (kR * B) ≤ eps * Z / B := by
    apply (div_le_div_iff₀ (by positivity) hB).mpr
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY heps0) hB.le
    convert h1 using 1
    ring
  have hx0' : eps * absx0 / B ≤ eps * Z / B := by
    apply (div_le_div_iff₀ hB hB).mpr
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx0 heps0) hB.le
  have hR_eq : 2 * eps * Z / B - D / (2 * B) - absxK / (4 * B) =
      -(1 / 4 - 2 * eps) * Z / B - D / (4 * B) := by
    rw [hZeq]
    field_simp
    ring
  have hup1 : X0 ≤ (MpP + Ms) * B + kR * Mp * B + eps * Z / B + eps * Z / B -
      D / (2 * B) - absxK / (4 * B) := by
    calc X0 ≤ _ := hup
      _ ≤ _ := by
        gcongr
  have hEqT1 : (MpP + Ms) * B + kR * Mp * B + eps * Z / B + eps * Z / B -
      D / (2 * B) - absxK / (4 * B) =
      (MpP + Ms + kR * Mp) * B + (2 * eps * Z / B - D / (2 * B) - absxK / (4 * B)) := by
    ring
  have hDterm : (0 : ℝ) ≤ D / (4 * B) := by positivity
  have hup3 : X0 ≤ (MpP + Ms + kR * Mp) * B - (1 / 4 - 2 * eps) * Z / B := by
    have h2 : X0 ≤ (MpP + Ms + kR * Mp) * B + (-(1 / 4 - 2 * eps) * Z / B - D / (4 * B)) := by
      calc X0 ≤ _ := hup1
        _ = _ := hEqT1
        _ ≤ _ := by
          apply add_le_add_right
          rw [hR_eq]
    have h3 : (MpP + Ms + kR * Mp) * B + (-(1 / 4 - 2 * eps) * Z / B - D / (4 * B)) ≤
        ((MpP + Ms + kR * Mp) * B - (1 / 4 - 2 * eps) * Z / B) - D / (4 * B) := by
      apply le_of_eq
      ring
    have h4 : ((MpP + Ms + kR * Mp) * B - (1 / 4 - 2 * eps) * Z / B) - D / (4 * B) ≤
        (MpP + Ms + kR * Mp) * B - (1 / 4 - 2 * eps) * Z / B := by
      linarith
    exact le_trans (le_trans h2 h3) h4
  have hZgtB : (1 / 4 - 2 * eps) * (A * B ^ 2) / B < (1 / 4 - 2 * eps) * Z / B := by
    apply (div_lt_div_iff₀ hB hB).mpr
    have h := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hZgt hcpos) hB
    convert h using 1
  have hsq : (1 / 4 - 2 * eps) * (A * B ^ 2) / B = (1 / 4 - 2 * eps) * A * B := by
    field_simp
  rw [hsq] at hZgtB
  have hAB := mul_lt_mul_of_pos_right hA hB
  have hEqAB : (MpP + Ms + kR * Mp - (1 / 4 - 2 * eps) * A) * B =
      (MpP + Ms + kR * Mp) * B - (1 / 4 - 2 * eps) * A * B := by ring
  rw [hEqAB] at hAB
  have hEqNeg : (-ML) * B = -(ML * B) := by ring
  rw [hEqNeg] at hAB
  linarith [hup3, hZgtB, hlow, hAB]
end TetrominoDeposition.Cell.PhysicalScaleRatio
