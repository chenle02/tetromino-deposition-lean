/-
Le Chen. One strict chord gives a smaller fluctuation power. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.MeanTailLayer

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace ChordSaving

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → ℝ} {D δ ε t q x s : ℝ}

lemma factor (hε : 0 ≤ ε) (he : ε ≤ 1/2) (ht : 1 ≤ t) (hs : 1 ≤ s) (hs' : s ≤ t)
    (hr : t^((1:ℝ)/2-δ)*t^ε = s) (hx : s ≤ x) :
    t^((1:ℝ)/2-δ)*(t+x)^ε ≤ 2*s*(x/s)^((1:ℝ)/2) := by
  have hp := zero_lt_one.trans_le ht
  have hp' := zero_lt_one.trans_le hs
  have hr' : 1 ≤ x/s := (one_le_div hp').mpr hx
  have h₁ : t+x ≤ 2*(t*(x/s)) := by
    have h₂ : t ≤ t*(x/s) := le_mul_of_one_le_right hp.le hr'
    have h₃ : x ≤ t*(x/s) := by
      calc
        x = s*(x/s) := (mul_div_cancel₀ x hp'.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hs' (zero_le_one.trans hr')
    linarith only [h₂,h₃]
  have h₄ : (t+x)^ε ≤ 2*(t^ε*(x/s)^((1:ℝ)/2)) := by
    refine (Real.rpow_le_rpow (by linarith only [hp,hp',hx]) h₁ hε).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity),Real.mul_rpow hp.le (by positivity)]
    have h₅ : (2:ℝ)^ε ≤ 2 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by linarith only [he] : ε ≤ 1)
    exact mul_le_mul h₅ (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hr' he) (by positivity)) (by positivity) (by norm_num)
  calc
    _ ≤ t^((1:ℝ)/2-δ)*(2*(t^ε*(x/s)^((1:ℝ)/2))) :=
      mul_le_mul_of_nonneg_left h₄ (Real.rpow_nonneg hp.le _)
    _ = 2*(t^((1:ℝ)/2-δ)*t^ε)*(x/s)^((1:ℝ)/2) := by ring
    _ = _ := by rw [hr]

/-- A tail with the envelope at regularization zero has a fourth moment
of the smaller power. -/
lemma moment (hi : Integrable X P) (hD : 1 ≤ D) (hε : 0 ≤ ε) (hεδ : ε ≤ δ) (hδ : δ ≤ 1/2)
    (ht : 1 ≤ t) (hq : 16 ≤ q)
    (hh : ∀ x : ℝ, 0 < x → P.real {ω | x < |X ω|} ≤ (D*(t^((1:ℝ)/2-δ)*(t+x)^ε)/x)^q) :
    Integrable (fun ω => (X ω)^4) P ∧
      (∫ ω, (X ω)^4 ∂P) ≤ (2*(2*D)^2*t^(1/2-(δ-ε)))^4 := by
  have hp := zero_lt_one.trans_le ht
  let s := t^(1/2-(δ-ε))
  have hs : 1 ≤ s := Real.one_le_rpow ht (by linarith only [hε,hδ])
  have hs' : s ≤ t := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le ht (by linarith only [hεδ] : 1/2-(δ-ε) ≤ 1)
  have hr : t^((1:ℝ)/2-δ)*t^ε = s := by
    rw [← Real.rpow_add hp]; unfold s; congr 1; ring
  have hp' := zero_lt_one.trans_le hs
  let L := (2*D)^2*s
  have hl : s ≤ L := le_mul_of_one_le_left hp'.le (one_le_pow₀ (by linarith only [hD]))
  have hL := hp'.trans_le hl
  have key : ∀ x : ℝ, L ≤ x → P.real {ω | x < |X ω-0|} ≤ (L/x)^8 := by
    intro x hx
    have hxp := hL.trans_le hx
    have hsx := hl.trans hx
    have hu : 0 < L/x := by positivity
    have hu' : L/x ≤ 1 := (div_le_one hxp).mpr hx
    have hb : D*(t^((1:ℝ)/2-δ)*(t+x)^ε)/x ≤ (L/x)^((1:ℝ)/2) := by
      rw [div_le_iff₀ hxp]
      refine (mul_le_mul_of_nonneg_left (factor hε (hεδ.trans hδ) ht hs hs' hr hsx)
        (by linarith only [hD])).trans (le_of_eq ?_)
      rw [← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow]
      unfold L
      rw [mul_div_assoc,Real.sqrt_mul (by positivity),Real.sqrt_sq (by linarith only [hD])]
      have he : s*√(x/s) = √(s/x)*x := by
        rw [Real.sqrt_div hxp.le,Real.sqrt_div hp'.le]
        have h₁ := Real.sqrt_pos.mpr hp'
        have h₂ := Real.sqrt_pos.mpr hxp
        field_simp
        rw [Real.sq_sqrt hp'.le,Real.sq_sqrt hxp.le]
      linear_combination (2*D)*he
    simp only [sub_zero]
    refine (hh x hxp).trans
      ((Real.rpow_le_rpow (by positivity) hb (by linarith only [hq])).trans ?_)
    rw [← Real.rpow_mul hu.le]
    refine (Real.rpow_le_rpow_of_exponent_ge hu hu'
      (by linarith only [hq] : (8:ℝ) ≤ 1/2*q)).trans_eq ?_
    exact_mod_cast Real.rpow_natCast (L/x) 8
  obtain ⟨h₁,h₂⟩ := MeanTail.fourth hi hL key
  simp only [sub_zero] at h₁ h₂
  refine ⟨h₁,h₂.trans ?_⟩
  have he : 2*(2*D)^2*t^(1/2-(δ-ε)) = 2*L := by unfold L s; ring
  rw [he,show (2*L)^4 = 16*L^4 by ring]
  linarith only [pow_pos hL 4]

end ChordSaving

end TetrominoDeposition.Cell
