/-
Le Chen. Joining prescribed sites and controlling many terminals. Book, Chapter 14. Physical
units at fixed positive fraction.
-/
module

public import TetrominoDeposition.Cell.DoubleEnvelope

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C : ℝ}

lemma many_constant (hr : 0 ≤ r) (hq : 8 ≤ q) :
    4000*(1026000*r)^q + 2*(2*r)^q ≤ (10000000*r)^q := by
  have hq' : 0 ≤ q := by linarith
  have h₀ : 0 ≤ 1026000*r := by positivity
  have h₁ := Real.rpow_le_rpow (by positivity : 0 ≤ 2*r)
    (by linarith : 2*r ≤ 1026000*r) hq'
  have h₂ : (4002:ℝ) ≤ (8:ℝ)^q := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 8) hq)
    norm_num
  refine le_trans (b:=4002*(1026000*r)^q) (by linarith only [h₁]) ?_
  refine (mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg h₀ _)).trans ?_
  rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 8) h₀]
  exact Real.rpow_le_rpow (by positivity) (by linarith) hq'

lemma many_bill (hH : H.Valid) (hr : H.τ+H.ε ≤ 1) (hq : 8 ≤ q)
    (ht : 1 ≤ T) (hw : |w| < a) (hs : 0 < (s:ℝ)) (he : 0 < e)
    (v : ℝ → ℝ) :
    let r := envelope H v a w s e/e
    4000*(pieceBound H v a w s e e)^q + T^(-10*q) + 2*(2*r)^q ≤
      (10000000*r)^q + T^(-5*q) := by
  intro r
  have hr' : 0 ≤ r := div_nonneg (envelope_nonneg hH hw hs v e) he.le
  have hh : 0 ≤ pieceBound H v a w s e e := by
    change 0 ≤ 513000*r*(1+e/e)^(H.τ+H.ε)
    positivity
  have hu : pieceBound H v a w s e e ≤ 1026000*r := by
    change 513000*r*(1+e/e)^(H.τ+H.ε) ≤ _
    rw [div_self he.ne']
    have h₂ := Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 1+1) hr
    rw [Real.rpow_one] at h₂
    linarith only [mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 513000*r)]
  have hb := Real.rpow_le_rpow hh hu (by linarith : 0 ≤ q)
  have hf := Real.rpow_le_rpow_of_exponent_le ht (by linarith : -10*q ≤ -5*q)
  linarith only [hf,hb,many_constant hr' hq]

end Chord

end TetrominoDeposition.Cell
