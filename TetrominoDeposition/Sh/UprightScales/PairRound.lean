/-
Le Chen. T:sh-order, I4a, following SQ1 Q4e. Absorbing the last tail and the integer
rounding loss. Book, Chapter 20. Adapted from Sh/Scales/PairRound.lean for the upright bar
(move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.PairScales

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.UprightScales.Compare

open Graphical
open Cell (initialWindow)

universe u

open TetrominoDeposition.Sh.UprightScales.Path Ages.Diagram

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {T t r s : Time} {v B w C c z σ D h a b : ℝ}

lemma order_four (T : Time) : order T ^ 4 = (T:ℝ) := by
  unfold order
  rw [← Real.rpow_mul_natCast T.coe_nonneg]
  norm_num

lemma order_one (hT : 1 ≤ T) : 1 ≤ ⌊order T⌋₊ :=
  Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow (by exact_mod_cast hT) (by norm_num))

def lastCost (d : ℝ) := (Nat.factorial 8:ℝ)*(2/d)^8

lemma last_tail (hc : 0 < c) (hT : 1 ≤ T) :
    Real.exp (-(c*⌊order T⌋₊)) * (T:ℝ)^2 ≤ lastCost c := by
  let m := (⌊order T⌋₊:ℝ)
  have hm : 1 ≤ m := by unfold m; exact_mod_cast order_one hT
  have hq : order T ≤ 2*m := by
    have hu : order T < m+1 := Nat.lt_floor_add_one _
    linarith
  have h₁ := Real.pow_div_factorial_le_exp (c*m) (by positivity) 8
  rw [div_le_iff₀ (by positivity)] at h₁
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
  calc
    _ = order T ^ 8 := by rw [show 8 = 4*2 from rfl,pow_mul,order_four]
    _ ≤ (2*m)^8 := pow_le_pow_left₀ (Real.rpow_nonneg T.coe_nonneg _) hq _
    _ = (c*m)^8*(2/c)^8 := by rw [← mul_pow]; congr 1; field_simp
    _ ≤ _ := by
      unfold lastCost
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h₁ (by positivity)

lemma rounded {n k r e t H K : ℝ} (hk : 0 < k) (hB : 1 ≤ B) (hh : 0 < h)
    (hc : 0 < c) (ht : 0 < t) (hc' : c ≤ h*t)
    (hl : n ≤ k*(B/h)) (hu : k*(B/h) ≤ n+1)
    (hr : 0 ≤ r) (hK : 0 ≤ K) (he : e ≤ K) (ha : n*e ≤ H*B + n*r/t) :
    e ≤ ((H + k*r/c + K)/k)*h := by
  rw [← mul_div_assoc, div_le_iff₀ hh] at hu
  rw [← mul_div_assoc, le_div_iff₀ hh] at hl
  have hb : n*h*r/t ≤ k*B*r*h/c := by
    rw [div_le_div_iff₀ ht hc]
    calc
      _ ≤ k*B*r*(h*t) := mul_le_mul (mul_le_mul_of_nonneg_right hl hr) hc'
        hc.le (by have := zero_lt_one.trans_le hB; positivity)
      _ = _ := by ring
  have hb' : n*r/t*h ≤ k*r/c*B*h := by
    convert hb using 1 <;> ring
  have hp := zero_lt_one.trans_le hB
  rw [div_mul_eq_mul_div,le_div_iff₀ hk]
  apply le_of_mul_le_mul_right _ hp
  have hx' : (k*B-n*h)*e ≤ B*h*K := by
    exact (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hl)).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hu,mul_le_mul_of_nonneg_right hB hh.le]) hK)
  linarith only [hx',hb',mul_le_mul_of_nonneg_right ha hh.le]

end TetrominoDeposition.Sh.UprightScales.Compare
