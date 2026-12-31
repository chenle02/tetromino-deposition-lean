/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.StripScale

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

lemma strip_lower (ht : 1 ≤ T) (hl : 1 ≤ X) (hs : X ≤ L) (hL : L ≤ tp T 1002)
    (hh : tp T 499 ≤ h) (hA : 1 ≤ A) :
    tp T 248*X^((1:ℝ)/4) ≤ pieceTolerance L (A*h) X := by
  have hx := zero_lt_one.trans_le hl
  have h₁ := hx.trans_le hs
  have hp := zero_le_one.trans ht
  have h₂ : L^((1:ℝ)/4) ≤ tp T 251 := by
    refine (Real.rpow_le_rpow h₁.le hL (by norm_num : (0:ℝ) ≤ 1/4)).trans ?_
    unfold tp
    rw [← Real.rpow_mul hp]
    exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
  have h₃ : tp T 248*L^((1:ℝ)/4) ≤ A*h := by
    refine (mul_le_mul_of_nonneg_left h₂ (tp_pos ht _).le).trans ?_
    rw [tp_mul ht,show (248:ℝ)+251 = 499 by norm_num]
    exact hh.trans (le_mul_of_one_le_left ((tp_pos ht _).le.trans hh) hA)
  rw [pieceTolerance,Real.div_rpow hx.le h₁.le,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ X^((1:ℝ)/4))]

lemma long_tolerance (ht : 1 ≤ T) (hl : tp T 960 ≤ X) (hs : X ≤ L) (hL : L ≤ tp T 1002)
    (hh : tp T 499 ≤ h) (hA : 1 ≤ A) :
    tp T 480 ≤ pieceTolerance L (A*h) X := by
  have h₁ := (one_le_tp ht (by norm_num : (0:ℝ) ≤ 960)).trans hl
  have h₂ : tp T 240 ≤ X^((1:ℝ)/4) := by
    refine le_trans ?_ (Real.rpow_le_rpow (tp_pos ht _).le hl (by norm_num : (0:ℝ) ≤ 1/4))
    unfold tp
    rw [← Real.rpow_mul (zero_le_one.trans ht)]
    exact le_of_eq (by norm_num)
  refine le_trans ?_ (strip_lower ht h₁ hs hL hh hA)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂ (tp_pos ht _).le)
  rw [tp_mul ht]
  exact tp_mono ht (by norm_num)

end Chord

end TetrominoDeposition.Cell
