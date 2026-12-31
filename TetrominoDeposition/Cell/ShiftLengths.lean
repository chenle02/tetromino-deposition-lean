/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.RampScales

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

lemma scale_lengths (hA : 1 ≤ A) (hs : (s:ℝ) = (l:ℝ)*A^2000)
    (hd : (d:ℝ) = (l:ℝ)*A^800) : (l:ℝ) ≤ (d:ℝ) ∧ d ≤ s ∧
      (d:ℝ)*A^1200 = (s:ℝ) := by
  have he : (d:ℝ)*A^1200 = (s:ℝ) := by
    rw [hd,mul_assoc,← pow_add,hs]
  refine ⟨by rw [hd];exact le_mul_of_one_le_right l.coe_nonneg (one_le_pow₀ hA),?_,he⟩
  have hu : (d:ℝ) ≤ s :=
    (le_mul_of_one_le_right d.coe_nonneg (one_le_pow₀ hA)).trans_eq he
  exact_mod_cast hu

lemma parents_le (hp : 0 < (T:ℝ)) (hR : 1 ≤ R) (hl : (T:ℝ)/R ≤ (s:ℝ))
    (hj : (j:Time)*s = T) : (j:ℝ) ≤ R := by
  have hr := zero_lt_one.trans_le hR
  have hs := (div_pos hp hr).trans_le hl
  have he : (j:ℝ)*(s:ℝ) = T := by exact_mod_cast hj
  apply le_of_mul_le_mul_right _ hs
  rw [he,mul_comm]
  exact (div_le_iff₀ hr).mp hl

lemma ratio_root (hp : 0 < (T:ℝ)) (hj : (j:Time)*s = T) :
    (j:ℝ)*Real.sqrt ((s:ℝ)/T)*Real.sqrt ((s:ℝ)/T) = 1 := by
  have he : (j:ℝ)*(s:ℝ) = T := by exact_mod_cast hj
  rw [mul_assoc,Real.mul_self_sqrt (by positivity),← mul_div_assoc,he,div_self hp.ne']

end Chord

end TetrominoDeposition.Cell
