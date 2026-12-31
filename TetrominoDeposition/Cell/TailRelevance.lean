/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.TailDuration
public import TetrominoDeposition.Cell.RegularizedTime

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

lemma relevance_power (hr : 1 ≤ r) (ht : 1 ≤ X)
    (hu : r*X^((1:ℝ)/2-δ) ≤ X^δ * longScale δ X * r^((1:ℝ)/4)) :
    r ≤ X^(4*δ) := by
  have hp := zero_lt_one.trans_le hr
  have hx := zero_lt_one.trans_le ht
  rw [longScale,← Real.rpow_add hx] at hu
  refine (Real.rpow_le_rpow_iff hp.le (by positivity)
    (show (0:ℝ) < 3/4 by norm_num)).mp ?_
  rw [← Real.rpow_mul hx.le]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < r^((1:ℝ)/4))
  rw [← Real.rpow_add hp,show (3:ℝ)/4+1/4 = 1 by norm_num,Real.rpow_one]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < X^((1:ℝ)/2-δ))
  rw [mul_right_comm _ (r^((1:ℝ)/4)),← Real.rpow_add hx,
    show 4*δ*(3/4)+(1/2-δ) = δ+(1/2+δ) by ring]
  exact hu

omit [IsProbabilityMeasure P] in
lemma ChoiceLevel.relevant
    (hs : ChoiceLevel P F (envelope H v a w X) b m z q r A)
    (hH : H.Valid) (hw : |w| < a) (ht : 1 ≤ X) (hq : 0 < q)
    (hA : 1 ≤ A) (ht' : 3*A*D ≤ X^H.δ)
    (hc : CeilingLaw P F m q (D*longScale H.δ X)) :
    r ≤ X^(4*H.δ) := by
  have hz := hc b z hs.pos
  rw [hs.law] at hz
  have hh := fourth_ceiling hs.large hq hz
  have hp := zero_lt_one.trans_le ht
  have hL : 0 < longScale H.δ X := by unfold longScale; positivity
  have h₀ := zero_lt_one.trans_le hA
  have h₁ := zero_lt_one.trans_le hs.large
  have h₂ := (div_le_iff₀ (by positivity : 0 < 3*A)).mp hs.first
  apply relevance_power hs.large ht
  refine (mul_le_mul_of_nonneg_left (tail_duration (v:=v) hH hw ht z) h₁.le).trans
    (h₂.trans ?_)
  calc
    z*(3*A) ≤ D*longScale H.δ X*r^((1:ℝ)/4)*(3*A) := by gcongr
    _ = (3*A*D)*longScale H.δ X*r^((1:ℝ)/4) := by ring
    _ ≤ _ := by gcongr

end Chord

end TetrominoDeposition.Cell
