/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.TailPowers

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

def losesMedian (P : Measure Ω) (F : Ω → ℝ) (m q A : ℝ) (B : ℝ → ℝ) :=
  ∃ x : ℝ, 0 < x ∧ A⁻¹ < x*(P.real {ω | x < |F ω-m|})^(1/q)/B x

lemma either_side (P : Measure Ω) [IsProbabilityMeasure P] (F : Ω → ℝ) (m x : ℝ) :
    ∃ b : Bool, P.real {ω | x < |F ω-m|} ≤ 2*sideMass P F b m x := by
  have hu : P.real {ω | x < |F ω-m|} ≤ sideMass P F true m x+sideMass P F false m x := by
    refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
    intro ω hω
    change x < |F ω-m| at hω
    change x < F ω-m ∨ x < m-F ω
    rcases lt_abs.mp hω with h|h
    · exact Or.inl h
    exact Or.inr (by linarith)
  rcases le_total (sideMass P F true m x) (sideMass P F false m x) with h|h
  · exact ⟨false,by linarith⟩
  exact ⟨true,by linarith⟩

lemma side_lower (hf : Controlled B ε) (hq : 1 ≤ q) (hA : 1 ≤ A)
    (hl : losesMedian P F m q A B) :
    ∃ b : Bool, ∃ x : ℝ, 0 < x ∧ 1/(2*A) < sideRatio P F B q b m x := by
  obtain ⟨x,hx,he⟩ := hl
  obtain ⟨b,hb⟩ := either_side P F m x
  have ht := zero_lt_one.trans_le hq
  have h₀ := zero_lt_one.trans_le hA
  have hp := side_nonneg P F b m x
  have h₁ := Real.rpow_le_rpow measureReal_nonneg hb (by positivity : (0:ℝ) ≤ 1/q)
  rw [Real.mul_rpow (by norm_num) hp] at h₁
  have h₂ : (2:ℝ)^(1/q) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      ((div_le_one ht).mpr hq)).trans_eq (Real.rpow_one _)
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg hp _))
  have hB := zero_lt_one.trans_le (hf.lower x hx)
  refine ⟨b,x,hx,?_⟩
  have h₄ := he.trans_le (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₃ hx.le) hB.le)
  unfold sideRatio
  field_simp at h₄ ⊢
  linarith only [h₄]

end Chord

end TetrominoDeposition.Cell
