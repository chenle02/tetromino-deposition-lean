/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.RangeRatios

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

variable {J W η ρ z₀ : ℝ}

structure RangeCutoff (v : ℝ → ℝ) (a R T : ℝ) : Prop where
  time : 1 ≤ T
  ceiling : 2*T ≤ tp T 1002
  period : R^((12020:ℝ)) ≤ T
  tiny : R ≤ T^((1:ℝ)/2000)
  minSite : a ≤ tp T 480
  velocity : v 0+a ≤ tp T 248
  strip : R^8*((4*|leftRate v a|+2)*T)+2 ≤ T^2

lemma range_cutoff (v : ℝ → ℝ) (a R : ℝ) : ∀ᶠ T : ℝ in atTop, RangeCutoff v a R T := by
  filter_upwards [eventually_ge_atTop (1:ℝ),tp_absorb (by norm_num : (1000:ℝ) < 1002) 2,
    eventually_ge_atTop (R^((12020:ℝ))),
    tp_grows (by norm_num : (0:ℝ) < 1/2) R,
    tp_grows (by norm_num : (0:ℝ) < 480) a,
    tp_grows (by norm_num : (0:ℝ) < 248) (v 0+a),
    eventually_ge_atTop (R^8*(4*|leftRate v a|+2)+2)] with T ht h₁ h₂ h₃ h₄ h₅ h₆
  rw [show tp T 1000 = T by norm_num [tp]] at h₁
  rw [tp,show ((1:ℝ)/2)/1000 = 1/2000 by norm_num] at h₃
  refine ⟨ht,h₁,h₂,h₃,h₄,h₅,?_⟩
  linarith only [ht,mul_le_mul_of_nonneg_right h₆ (zero_le_one.trans ht)]

end Chord

end TetrominoDeposition.Cell
