/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.SiteScale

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
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C L R ν Z A U Y : ℝ}

variable {m : Marks} {i j k : ℤ} {f : Finset ℝ} {F J : ℝ} {t₀ t₁ t₂ : Time}

lemma site_cost (ht : 1 ≤ T) (hq : 8 ≤ q)
    (hu : 0 < U) (hu' : U ≤ tp T (-2)) (hp : 0 ≤ p) (hp' : U*p ≤ T) :
    U^(10000*q+2)*p^2 ≤ T^(-15*q) := by
  have hT := zero_lt_one.trans_le ht
  rw [Real.rpow_add hu,Real.rpow_two,mul_assoc,← mul_pow]
  refine (mul_le_mul
    (Real.rpow_le_rpow hu.le hu' (by linarith : 0 ≤ 10000*q))
    (pow_le_pow_left₀ (mul_nonneg hu.le hp) hp' 2) (sq_nonneg _)
    (Real.rpow_nonneg (tp_pos ht _).le _)).trans ?_
  unfold tp
  rw [← Real.rpow_mul hT.le,← Real.rpow_two,← Real.rpow_add hT]
  exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)

lemma very_small_budget (ht : 1 ≤ T) (hr : 1 ≤ r) (hr' : r ≤ T) (hq : 8 ≤ q)
    (hR : 0 < R) (hR' : R^((12020:ℝ)) ≤ T) (hs : 1 ≤ X)
    (hl : X ≤ L) (hu : L ≤ T^2) :
    T^2*T^(-15*q) ≤ stripBudget R r q*(X/L)^2 := by
  have h₀ := zero_lt_one.trans_le hr
  have hT := zero_lt_one.trans_le ht
  have hL := (zero_lt_one.trans_le hs).trans_le hl
  have h₁ : T^(-(1:ℝ)) ≤ R^(-(12020:ℝ)) := by
    rw [Real.rpow_neg hT.le,Real.rpow_neg hR.le,Real.rpow_one]
    exact inv_anti₀ (by positivity) hR'
  have h₂ : T^(-q) ≤ r^(-q) :=
    Real.rpow_le_rpow_of_nonpos h₀ hr' (by linarith)
  have h₃ : T^(-(2:ℝ)) ≤ X/L := by
    rw [Real.rpow_neg hT.le,Real.rpow_two,← one_div]
    exact div_le_div₀ (zero_le_one.trans hs) hs hL hu
  refine le_trans ?_ (mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity))
    (pow_le_pow_left₀ (by positivity) h₃ 2) (sq_nonneg _) (mul_nonneg (Real.rpow_nonneg hR.le _) (Real.rpow_nonneg h₀.le _)))
  rw [← Real.rpow_two,← Real.rpow_two,← Real.rpow_mul hT.le,← Real.rpow_add hT,
    ← Real.rpow_add hT,← Real.rpow_add hT]
  exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)

end Chord

end TetrominoDeposition.Cell
