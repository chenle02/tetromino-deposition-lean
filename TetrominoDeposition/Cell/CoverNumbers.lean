/-
Le Chen. Numbers for the local cover: the slopes from the secant bound, the powers at each
level, and the final exponent. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.CoverTests
public import TetrominoDeposition.Cell.EvenVelocity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set

namespace TetrominoDeposition.Cell

open Graphical

universe v

namespace SpatialTest

lemma secant_neg {V : ℝ → ℝ} (hV : ∀ x, V (-x) = V x) (x y : ℝ) :
    secant V (-y) (-x) = -secant V x y := by
  simp only [secant, hV]
  rw [neg_sub_neg, ← neg_sub (V y) (V x), neg_div]

/-- The slopes of P:power-secants for the common speed, which is even. -/
lemma slope_data {α : unitInterval} (hα : 0 < (α:ℝ)) (hs : PriceSlopes.{v} α) {V : ℝ → ℝ}
    (hV : ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Bits), MarkedClocks α P N B → velocity P N (marks ∘ B) = V) :
    (∀ x, V (-x) = V x) ∧ ∃ p cs : ℝ, 1 ≤ p ∧ 0 < cs ∧ ∀ b ∈ Ioc (0:ℝ) 1, ∃ u β : ℕ → ℝ, ∀ j : ℕ,
      0 < u (j+1) ∧ u (j+1) < β j ∧ β j < u j ∧ u j ≤ b/2 ∧
      cs * b^p * (2:ℝ)^(-p*j) ≤ min (β j - u (j+1)) (u j - β j) *
        (secant V (β j) (u j) - secant V (u (j+1)) (β j)) := by
  obtain ⟨Ω₀,_,Q,_,M,D,g⟩ := bits_exist.{v} α
  have hVQ := hV Ω₀ Q M D g
  refine ⟨fun x => by rw [← hVQ]; exact cell_even g x,?_⟩
  obtain ⟨a,γ,C,p,cs,_,_,_,hp,hcs,hX⟩ := hs
  let X : Ages.Diagram Ω₀ := ⟨α,hα,Q,inferInstance,M,D,g⟩
  have hSec := (hX Ω₀ X rfl).2
  have hK : ∀ x, X.physicalGap x = V x - V 0 := fun x => by
    change velocity Q M (marks ∘ D) x - velocity Q M (marks ∘ D) 0 = _
    rw [hVQ]
  refine ⟨p,cs,hp,hcs,fun b hb => ?_⟩
  obtain ⟨u,β,h⟩ := hSec b hb
  refine ⟨u,β,fun j => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h j
  refine ⟨h₁,h₂,h₃,h₄,?_⟩
  simp only [hK, sub_sub_sub_cancel_right] at h₅
  exact h₅

lemma pow_level {p om : ℝ} (hom : 0 < om) (j : ℕ) :
    ((2:ℝ)^(-p*j))^2 = ((4:ℝ)^(p/om))^(-((j:ℝ)*om)) := by
  have h4 : (4:ℝ) = (2:ℝ)^(2:ℝ) := by rw [Real.rpow_two]; norm_num
  have e₁ : ((2:ℝ)^(-p*j))^2 = (2:ℝ)^(2*(-(p*j))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; push_cast; ring
  have e₂ : ((4:ℝ)^(p/om))^(-((j:ℝ)*om)) = (2:ℝ)^(2*(-(p*j))) := by
    rw [← Real.rpow_mul (by norm_num), h4, ← Real.rpow_mul (by norm_num)]
    congr 1; field_simp
  rw [e₁, e₂]

lemma band_pow {b p : ℝ} (hb : 0 ≤ b) : (b^p)^2 = b^(2*p) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hb]
  congr 1; push_cast; ring

/-- The gap at level j against the scale of that level. -/
lemma delta_sq {cs b p om : ℝ} (hcs : 0 < cs) (hb : 0 < b) (hb1 : b ≤ 1) (hp : 1 ≤ p)
    (hom : 0 < om) (j : ℕ) :
    (min 1 cs)^2 * b^(2*p) * ((4:ℝ)^(p/om))^(-((j:ℝ)*om)) ≤
      (min 1 (cs * b^p * (2:ℝ)^(-p*j)))^2 := by
  have q₁ : 0 ≤ b^p := Real.rpow_nonneg hb.le p
  have q₂ : b^p ≤ 1 := Real.rpow_le_one hb.le hb1 (by linarith)
  have q₃ : 0 < (2:ℝ)^(-p*j) := Real.rpow_pos_of_pos (by norm_num) _
  have q₄ : (2:ℝ)^(-p*j) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
    have : (0:ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith)
  have hq0 : 0 ≤ b^p * (2:ℝ)^(-p*j) := by positivity
  have hq1 : b^p * (2:ℝ)^(-p*j) ≤ 1 := by
    calc b^p * (2:ℝ)^(-p*j) ≤ 1*1 := mul_le_mul q₂ q₄ q₃.le zero_le_one
      _ = 1 := one_mul 1
  have hm0 : 0 < min 1 cs := lt_min one_pos hcs
  have hle : min 1 cs * (b^p * (2:ℝ)^(-p*j)) ≤ min 1 (cs * b^p * (2:ℝ)^(-p*j)) := by
    refine le_min ?_ ?_
    · calc min 1 cs * (b^p * (2:ℝ)^(-p*j)) ≤ 1*1 :=
            mul_le_mul (min_le_left _ _) hq1 hq0 zero_le_one
        _ = 1 := one_mul 1
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) hq0
  calc (min 1 cs)^2 * b^(2*p) * ((4:ℝ)^(p/om))^(-((j:ℝ)*om))
      = (min 1 cs * (b^p * (2:ℝ)^(-p*j)))^2 := by
        rw [← band_pow hb.le, ← pow_level hom j]; ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hle 2

/-- The final test against the exponent of the cover at the first scale. -/
lemma final_exp {b Y G p c : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hY : 1 ≤ Y) (hG : 1 ≤ G)
    (hp : 1 ≤ p) (hcG : c ≤ 1/(128*G^2)) :
    2*Real.exp (-Y) + 8*Real.exp (-(min ((b*Y/4)^2/(1+Y)) (b*Y/4))/(4*G^2)) ≤
      10*Real.exp (-(c * b^(2*p) * Y)) := by
  have hbp : b^(2*p) ≤ b^2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hb hb1 (by linarith)
  have hbp0 : 0 < b^(2*p) := Real.rpow_pos_of_pos hb _
  have hb2 : b^2 ≤ 1 := by nlinarith
  have hG2 : (1:ℝ) ≤ 128*G^2 := by nlinarith
  have hc1 : c ≤ 1 := hcG.trans (by rw [div_le_one (by positivity)]; exact hG2)
  have hm : b^2*Y/32 ≤ min ((b*Y/4)^2/(1+Y)) (b*Y/4) := by
    refine le_min ?_ ?_
    · rw [le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg (b*Y), mul_pos hb hb]
    · nlinarith [mul_pos hb (show (0:ℝ) < Y by linarith)]
  have t₁ : Real.exp (-Y) ≤ Real.exp (-(c * b^(2*p) * Y)) := by
    rw [Real.exp_le_exp, neg_le_neg_iff]
    have : c * b^(2*p) ≤ 1 := by
      calc c * b^(2*p) ≤ 1*1 := mul_le_mul hc1 (hbp.trans hb2) hbp0.le zero_le_one
        _ = 1 := one_mul 1
    nlinarith
  have t₂ : Real.exp (-(min ((b*Y/4)^2/(1+Y)) (b*Y/4))/(4*G^2)) ≤
      Real.exp (-(c * b^(2*p) * Y)) := by
    rw [Real.exp_le_exp, neg_div, neg_le_neg_iff]
    calc c * b^(2*p) * Y ≤ 1/(128*G^2) * b^2 * Y := by gcongr
      _ = b^2*Y/32/(4*G^2) := by field_simp; ring
      _ ≤ _ := by gcongr
  linarith

/-- The tests of one level added up. -/
lemma prob_sum {n S C₀ C X : ℝ} (hnS : n ≤ S) (hS : 1 ≤ S) (hC₀ : 0 < C₀)
    (hX : 0 < X) (hC : 2*C₀ + 10 ≤ C) (hC3 : 3 ≤ C) :
    n * (2 * (C₀ * (1+S)^2 * X)) + 10 * X ≤ C * (1+S)^C * X := by
  have h1 : n * (1+S)^2 ≤ (1+S)^3 := by
    calc n * (1+S)^2 ≤ (1+S) * (1+S)^2 := by gcongr; linarith
      _ = (1+S)^3 := by ring
  have h2 : (1:ℝ) ≤ (1+S)^3 := one_le_pow₀ (by linarith)
  have hpow : (1+S)^3 ≤ (1+S)^C := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  have h3 : (0:ℝ) ≤ (1+S)^3 := by positivity
  calc n * (2 * (C₀ * (1+S)^2 * X)) + 10 * X
      = 2*C₀*(n*(1+S)^2)*X + 10*1*X := by ring
    _ ≤ 2*C₀*(1+S)^3*X + 10*(1+S)^3*X := by gcongr
    _ = (2*C₀+10)*(1+S)^3*X := by ring
    _ ≤ C*(1+S)^C*X := by gcongr

end SpatialTest

end TetrominoDeposition.Cell
