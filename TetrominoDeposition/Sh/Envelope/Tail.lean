/-
Le Chen. P:sh-chord, A2-ENV. K2b gives a polynomial tail off the speed. The tail shift follows
Cell.Chord.tail_shifted with general prefactor and decay rate. Book, Chapter 20. Physical time
and centred tilt.
-/
module

public import TetrominoDeposition.Cell.PowerTailCost

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Envelope

open Graphical Cell Cell.Chord

variable {C c D R x y q s T δ : ℝ}

/-- Absorb the prefactor and a prescribed real moment order at the same time. -/
lemma powerCost (hC : 0 < C) (hq : 0 < q) (hy : 1 ≤ y) (he : (C+q)*y ≤ x) :
    C * Real.exp (-x) ≤ (y⁻¹)^q := by
  have hp := zero_lt_one.trans_le hy
  rw [Real.rpow_def_of_pos (by positivity), Real.log_inv]
  calc
    _ = Real.exp (Real.log C + -x) := by rw [Real.exp_add, Real.exp_log hC]
    _ ≤ _ := Real.exp_le_exp.mpr (by
      linarith only [he, Real.log_le_sub_one_of_pos hC, le_mul_of_one_le_right hC.le hy,
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp) hq.le, hq])

/-- Use T ≥ max 1 s to handle the short normalized durations as well. -/
lemma comparisonPower {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {m b : ℝ} (hC : 0 < C) (hc : 0 < c) (hq : 0 < q)
    (hs : 0 ≤ s) (hst : s ≤ T) (hT : 1 ≤ T) (hR : 1 ≤ R) (hT' : T ≤ R^2)
    (hd : 4 ≤ D) (hD : 2*(C+q) ≤ c*D)
    (hb : 0 ≤ b-m) (hshift : 2*(b-m) ≤ D*R)
    (ht : ∀ r : ℝ, 0 ≤ r → P.real {ω | r ≤ |X ω - m|} ≤
      C * Real.exp (-(c * min (r^2 / (1+s)) r))) (hx : 0 < x) :
    P.real {ω | x < |X ω - b|} ≤ (D*R/x)^q := by
  by_cases hz : x ≤ D*R
  · exact ((measureReal_mono (subset_univ _)).trans_eq probReal_univ).trans
      (Real.one_le_rpow ((one_le_div hx).mpr hz) hq.le)
  have hsub : {ω | x < |X ω - b|} ⊆ {ω | x/2 ≤ |X ω - m|} := by
    intro ω hω
    change x < |X ω - b| at hω
    change x/2 ≤ |X ω - m|
    have he := abs_sub_le (X ω) m b
    rw [abs_sub_comm m b, abs_of_nonneg hb] at he
    linarith only [he, hω, hz, hshift]
  have hp := zero_lt_one.trans_le hR
  have hdp : 0 < D := by linarith only [hd]
  have hy : 1 ≤ x/(D*R) := (one_le_div (by positivity)).mpr (le_of_not_ge hz)
  have hr : 2*R ≤ x/2 := by linarith only [hz, mul_le_mul_of_nonneg_right hd hp.le]
  have hl : x/2/R ≤ min ((x/2)^2/(1+s)) (x/2) := by
    refine (tail_minimum hT hR hT' hr).trans (min_le_min ?_ le_rfl)
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith only [hs])
      (by linarith only [hst])
  refine ((measureReal_mono hsub).trans (ht _ (by positivity))).trans ?_
  rw [← inv_div x (D*R)]
  apply powerCost hC hq hy
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl hc.le)
  field_simp
  linarith only [hD]

/-- Absorb the K2b bias on a longer clock. -/
lemma bias_below (hd : 0 < δ) (hs : 0 ≤ s) (hst : s ≤ T) (hT : 1 ≤ T) :
    Real.sqrt ((1+s) * Real.log (2+s)) ≤ logFactor δ * longScale δ T := by
  refine le_trans ?_ (bias_long (t := ⟨T, zero_le_one.trans hT⟩) hd hT)
  apply Real.sqrt_le_sqrt
  exact mul_le_mul (add_le_add_right hst 1)
    (Real.log_le_log (by linarith only [hs]) (add_le_add_right hst 2))
    (Real.log_nonneg (by linarith only [hs])) (by change 0 ≤ 1+T; linarith)

end TetrominoDeposition.Sh.Link.Envelope
