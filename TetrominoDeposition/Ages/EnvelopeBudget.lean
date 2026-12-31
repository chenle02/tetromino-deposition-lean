/-
Le Chen. The allowances for two ages at one fixed horizon and multiplier. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.Envelope
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages.Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
  {a c C u θ T K r p : ℝ}

lemma mul_le_budget (hs : X.ScoreBounds a c C) (hu : |u| ≤ a)
    (hK : 0 ≤ K) (hr : r ∈ Icc 1 T) :
    K * (1 + X.fluct r u) ≤ X.budget u θ T K r := by
  have hr₀ := zero_lt_one.trans_le hr.1
  have hT := hr₀.trans_le hr.2
  have he : (T/r)^θ * (r/T)^θ = 1 := by
    rw [← Real.mul_rpow (div_nonneg hT.le hr₀.le) (div_nonneg hr₀.le hT.le),
      div_mul_div_cancel₀ hr₀.ne', div_self hT.ne', Real.one_rpow]
  rw [budget, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hK
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_envelope hs hu hr)
    (Real.rpow_nonneg (div_nonneg hr₀.le hT.le) θ))
  rw [mul_assoc, he, mul_one]

lemma le_budget (hs : X.ScoreBounds a c C) (hu : |u| ≤ a)
    (hK : 1 ≤ K) (hr : r ∈ Icc 1 T) :
    1 + X.fluct r u ≤ X.budget u θ T K r :=
  (le_mul_of_one_le_left (add_nonneg zero_le_one (X.fluct_nonneg r u)) hK).trans
    (mul_le_budget hs hu (zero_le_one.trans hK) hr)

lemma budget_pos (hs : X.ScoreBounds a c C) (hu : |u| ≤ a)
    (hK : 1 ≤ K) (hr : r ∈ Icc 1 T) :
    0 < X.budget u θ T K r :=
  (add_pos_of_pos_of_nonneg zero_lt_one (X.fluct_nonneg r u)).trans_le (le_budget hs hu hK hr)

lemma budget_ratio (hs : X.ScoreBounds a c C) (hu : |u| ≤ a)
    (hK : 1 ≤ K) (hp : 1 ≤ p) (hpr : p ≤ r) (hrT : r ≤ T) :
    X.budget u θ T K r / X.budget u θ T K p = (r/p)^θ := by
  have hp₀ := zero_lt_one.trans_le hp
  have hr₀ := hp₀.trans_le hpr
  have hT := hr₀.trans_le hrT
  have he := envelope_pos (θ := θ) hs hu ((hp.trans hpr).trans hrT)
  unfold budget
  rw [mul_div_mul_left _ _ (mul_pos (zero_lt_one.trans_le hK) he).ne',
    ← Real.div_rpow (div_nonneg hr₀.le hT.le) (div_nonneg hp₀.le hT.le),
    div_div_div_cancel_right₀ hT.ne']

lemma budget_ratio_bounds (hs : X.ScoreBounds a c C) (hu : |u| ≤ a)
    (hK : 1 ≤ K) (hp : 1 ≤ p) (hpr : p ≤ r) (hrT : r ≤ T)
    (hθ : 0 < θ) (hθ' : θ < 1/4) :
    1 ≤ X.budget u θ T K r / X.budget u θ T K p ∧
    X.budget u θ T K r / X.budget u θ T K p ≤ r/p := by
  rw [budget_ratio hs hu hK hp hpr hrT]
  have h := (one_le_div (zero_lt_one.trans_le hp)).mpr hpr
  refine ⟨Real.one_le_rpow h hθ.le, ?_⟩
  exact (Real.rpow_le_rpow_of_exponent_le h (show θ ≤ 1 by linarith only [hθ'])).trans_eq
    (Real.rpow_one _)

end TetrominoDeposition.Ages.Diagram
