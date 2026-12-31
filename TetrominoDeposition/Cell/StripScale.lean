/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.StripSites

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

/-- A common probability allowance for one strip at full duration. -/
def stripBudget (R r q : ℝ) := R^(-(12020:ℝ))*r^(-q)

lemma budget_pos (hr : 0 < R) (hp : 0 < r) (q : ℝ) : 0 < stripBudget R r q := by
  unfold stripBudget
  positivity

lemma short_scale (ht : 1 ≤ T) (hl : 1 ≤ X) (hu : X ≤ tp T 960)
    (hs : X ≤ L) (hL : L ≤ tp T 1002) (hh : tp T 499 ≤ h) (hA : 1 ≤ A)
    (hC : C ≤ tp T 1) :
    C*longScale (1/1000) X ≤ tp T (-2)*pieceTolerance L (A*h) X := by
  have hx := zero_lt_one.trans_le hl
  have h₁ := hx.trans_le hs
  have hp := zero_le_one.trans ht
  have h₂ : X^((251:ℝ)/1000) ≤ tp T 241 := by
    refine (Real.rpow_le_rpow hx.le hu (by norm_num : (0:ℝ) ≤ 251/1000)).trans ?_
    unfold tp
    rw [← Real.rpow_mul hp]
    exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
  have h₃ : L^((1:ℝ)/4) ≤ tp T 251 := by
    refine (Real.rpow_le_rpow h₁.le hL (by norm_num : (0:ℝ) ≤ 1/4)).trans ?_
    unfold tp
    rw [← Real.rpow_mul hp]
    exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
  have he : X^((251:ℝ)/1000)*X^((1:ℝ)/4) = longScale (1/1000) X := by
    rw [← Real.rpow_add hx,longScale,show (251:ℝ)/1000+1/4 = 1/2+1/1000 by norm_num]
  have hh' := (tp_pos ht 499).trans_le hh
  rw [← he,pieceTolerance,Real.div_rpow hx.le h₁.le,
    ← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have h₄ : tp T 1*tp T 241*tp T 251 ≤ tp T (-2)*h := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (tp_pos ht _).le)
    rw [tp_mul ht,tp_mul ht,tp_mul ht]
    exact tp_mono ht (by norm_num)
  have h₅ := mul_le_mul (mul_le_mul hC h₂ (by positivity) (tp_pos ht _).le)
    h₃ (by positivity) (mul_pos (tp_pos ht _) (tp_pos ht _)).le
  have h₆ := h₅.trans (h₄.trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left hh'.le hA) (tp_pos ht _).le))
  linarith only [mul_le_mul_of_nonneg_right h₆
    (by positivity : 0 ≤ X^((1:ℝ)/4))]

end Chord

end TetrominoDeposition.Cell
