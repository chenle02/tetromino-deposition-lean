/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.TailCeiling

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

def nearTop (P : Measure Ω) (F : Ω → ℝ) (B : ℝ → ℝ) (b : Bool) (m z q : ℝ) :=
  ∀ b' : Bool, ∀ x : ℝ, 0 < x →
    (1-1/q)*sideRatio P F B q b' m x ≤ sideRatio P F B q b m z

lemma near_top (hf : Controlled B ε) (hq : 8 ≤ q) (hA : 1 ≤ A)
    (hl : losesMedian P F m q A B) (hc : CeilingLaw P F m q L) :
    ∃ b : Bool, ∃ z : ℝ, 0 < z ∧ 1/(3*A) ≤ sideRatio P F B q b m z ∧
      nearTop P F B b m z q := by
  have hp := zero_lt_one.trans_le hA
  have ht : 0 < q := by linarith
  let E : Set ℝ := {y | ∃ b : Bool, ∃ x : ℝ, 0 < x ∧ sideRatio P F B q b m x = y}
  obtain ⟨b,x,hx,hl'⟩ := side_lower hf (by linarith) hA hl
  have hx' : sideRatio P F B q b m x ∈ E := ⟨b,x,hx,rfl⟩
  have hu : BddAbove E := by
    refine ⟨L,?_⟩
    rintro _ ⟨b',y,hy,rfl⟩
    have hs := side_nonneg P F b' m y
    have hg : 1/(4*q) ≤ 1/q := one_div_le_one_div_of_le ht (by linarith)
    have hh := Real.rpow_le_rpow_of_exponent_ge' hs (side_one P F b' m y)
      (by positivity : (0:ℝ) ≤ 1/(4*q)) hg
    exact (div_le_self (by positivity) (hf.lower y hy)).trans
      ((mul_le_mul_of_nonneg_left hh hy.le).trans (hc b' y hy))
  have he := hl'.trans_le (le_csSup hu hx')
  have hs := (by positivity : 0 < 1/(2*A)).trans he
  have hd : 2/3 ≤ 1-1/q := by
    have h : 1/q ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hr : (1-1/q)*sSup E < sSup E :=
    mul_lt_of_lt_one_left hs (by linarith [show 0 < 1/q by positivity])
  obtain ⟨_,⟨d,z,hz,rfl⟩,hh⟩ := exists_lt_of_lt_csSup ⟨_,hx'⟩ hr
  refine ⟨d,z,hz,?_,fun b' y hy => (mul_le_mul_of_nonneg_left
    (le_csSup hu (show sideRatio P F B q b' m y ∈ E from ⟨b',y,hy,rfl⟩))
    (by linarith : 0 ≤ 1-1/q)).trans hh.le⟩
  calc
    _ = (2/3)*(1/(2*A)) := by field_simp
    _ ≤ _ := (mul_le_mul hd he.le (by positivity) (by linarith)).trans hh.le

end Chord

end TetrominoDeposition.Cell
