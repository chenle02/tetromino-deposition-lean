/-
Le Chen. Under failure of strict drop, the width per unit time changes arbitrarily little on a
prescribed finite interval. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.PhysicalExcess.Base
public import TetrominoDeposition.Cell.PhysicalScaleDropUpper

@[expose] public section
noncomputable section

open Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell.PhysicalExcess

open Graphical

variable {B v : ℝ → ℝ} {s : Time} {η : ℝ} {J : ℕ}

/-- Every pair of positive ages in the selected interval has comparable u. -/
def FlatInterval (B : ℝ → ℝ) (s : Time) (J : ℕ) (η : ℝ) : Prop :=
  ∀ x y : ℝ, (s:ℝ) ≤ x → x ≤ y → y ≤ (J:ℝ)*s →
    B x ^ 2 / x ≤ (1 + η) * (B y ^ 2 / y)

lemma little_change (hB : PhysicalScaleProps v B)
    (hno : ¬ ∃ J : ℝ, 1 < J ∧ ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∃ T : ℝ, ∀ s : ℝ, T ≤ s →
      (B (J * s)) ^ 2 / (J * s) ≤ θ * ((B s) ^ 2 / s))
    (hη : 0 < η) (J : ℕ) {T : ℝ} (hT : 1 ≤ T) :
    ∃ s : Time, T ≤ (s : ℝ) ∧ FlatInterval B s J η := by
  let A := max 2 (J:ℝ)
  have hA : 1 < A := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hc : 1 < 1 + η := by linarith
  have hf : ¬ ∀ s : ℝ, T ≤ s →
      B (A * s)^2 / (A * s) ≤ 1 / (1+η) * (B s ^ 2 / s) := fun g =>
    hno ⟨A,hA,1 / (1+η),by positivity, (div_lt_self zero_lt_one hc),T,g⟩
  push Not at hf
  obtain ⟨s,hs,ha⟩ := hf
  have hs₀ : 0 < s := zero_lt_one.trans_le (hT.trans hs)
  refine ⟨⟨s,hs₀.le⟩,hs,?_⟩
  intro x y hx hy hyA
  have hmono := PhysicalScaleDrop.u_antitone_of_sqrt_ratio hB.1 hB.2.2.2.2.2
  change s ≤ x at hx
  have hb := hmono y (A*s) (hs₀.trans_le (hx.trans hy))
    (hyA.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hs₀.le))
  rw [one_div,inv_mul_lt_iff₀ (by positivity)] at ha
  exact (hmono s x hs₀ hx).trans (ha.le.trans (mul_le_mul_of_nonneg_left hb (by positivity)))

lemma width_ratio (hB : PhysicalScaleProps v B) {ρ : ℝ} (hη : η ≤ ρ)
    {x y m : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hm : 0 < m) (he : y = m*x)
    (hflat : B x ^ 2 / x ≤ (1+η) * (B y ^ 2 / y)) :
    1 / m ≤ B x ^ 2 / B y ^ 2 ∧ B x ^ 2 / B y ^ 2 ≤ (1 + ρ) / m := by
  have hy := hx.trans_le hxy
  have hb := hB.1 y hy
  have hu := PhysicalScaleDrop.u_antitone_of_sqrt_ratio hB.1 hB.2.2.2.2.2 x y hx hxy
  have hflat' := hflat.trans (mul_le_mul_of_nonneg_right
    (add_le_add_right hη 1) (div_nonneg (sq_nonneg _) hy.le))
  rw [← mul_div_assoc] at hflat'
  rw [div_le_div_iff₀ hy hx, he] at hu
  rw [div_le_div_iff₀ hx hy, he] at hflat'
  constructor
  · apply (div_le_div_iff₀ hm (by positivity)).mpr
    apply le_of_mul_le_mul_right _ hx
    rw [he]
    linarith only [hu]
  · apply (div_le_div_iff₀ (by positivity) hm).mpr
    apply le_of_mul_le_mul_right _ hx
    rw [he]
    linarith only [hflat']

/-- Use the same integer multipliers in the block law and the scale tests. -/
def age (s : Time) (j : ℕ) : Time := (j:Time)*s

lemma age_coe (s : Time) (j : ℕ) : (age s j : ℝ) = (j:ℝ) * s := by
  simp only [age, NNReal.coe_mul, NNReal.coe_natCast]

lemma age_mul (s : Time) (m j : ℕ) : (age s (m*j) : ℝ) = (m:ℝ) * (age s j : ℝ) := by
  simp only [age_coe, Nat.cast_mul, mul_assoc]

lemma age_mono (s : Time) {i j : ℕ} (h : i ≤ j) :
    (age s i : ℝ) ≤ (age s j : ℝ) := by
  rw [age_coe,age_coe]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) s.coe_nonneg

lemma age_ge (s : Time) {j : ℕ} (hj : 1 ≤ j) : (s:ℝ) ≤ (age s j : ℝ) := by
  simpa [age] using age_mono s hj

end TetrominoDeposition.Cell.PhysicalExcess
