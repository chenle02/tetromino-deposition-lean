/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.RampMoment

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {T t s d l : Time} {i j : ℕ} {k : ℤ} {b : Bool}
  {v B : ℝ → ℝ} {F G U V : Ω → ℝ} {E : Set Ω}
  {a w h X e c D q r g m z x y p ε δ Z A C L R S W π Y : ℝ}

lemma tiny_mass (hR : 1 ≤ R) (hπ : 0 < π) (hq : 100 ≤ q)
    (hp : 0 ≤ p) (hu : p ≤ R^(-(10000:ℝ))*π) :
    p ≤ R^(-(8000:ℝ))*π ∧ effectiveMass π q p ≤ R^(-(8000:ℝ))*π := by
  have ht : 0 < q := by linarith
  have hr := zero_lt_one.trans_le hR
  have he : 4/q ≤ 1/5 := (div_le_iff₀ ht).mpr (by linarith)
  have hv := hu.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hR (by norm_num : -(10000:ℝ) ≤ -8000)) hπ.le)
  refine ⟨hv,?_⟩
  unfold effectiveMass
  split
  · have hi := Real.rpow_le_rpow (div_nonneg hp hπ.le)
      ((div_le_iff₀ hπ).mpr hu) (by linarith : 0 ≤ 1-4/q)
    rw [← Real.rpow_mul hr.le] at hi
    rw [mul_comm _ π]
    exact mul_le_mul_of_nonneg_left (hi.trans
      (Real.rpow_le_rpow_of_exponent_le hR (by linarith))) hπ.le
  exact hv

omit [IsProbabilityMeasure P] in
lemma Thin.tiny (hs : Thin P G π q S) (hR : 1 ≤ R) (hπ : 0 < π)
    (hq : 100 ≤ q) (he : P.real E ≤ R^(-(10000:ℝ))*π) :
    (∫ ω in E, G ω^2 ∂P) ≤ 12*R^(-(8000:ℝ))*S^2*π := by
  have h := (tiny_mass hR hπ hq measureReal_nonneg he).2
  refine (hs.bound E).trans ?_
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 12*S^2)]

end Chord

end TetrominoDeposition.Cell
