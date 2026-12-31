/-
Le Chen. The score envelope, both scales and truncated moments. Book, Chapter 14. Physical
units at fixed positive α.
-/
module

public import TetrominoDeposition.Cell.LayerMoment

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped Topology ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → ℝ} {q π p t k r a b S C x y : ℝ}

def powerTail (P : Measure Ω) (X : Ω → ℝ) (q π S : ℝ) :=
  ∀ k : ℝ, 1 ≤ k → P.real {ω | k*S < |X ω|} ≤ π*k^(-(q/2))

omit [IsProbabilityMeasure P] in
lemma scale_tail (ht : powerTail P X q π S) (hq : 8 ≤ q)
    (hk : 1 ≤ k) (hπ : 0 ≤ π) (hp : π*k^(-(q/2)) ≤ p) (ha : 1 ≤ a) :
    P.real {ω | a*(k*S) < |X ω|} ≤ p*(a^4)⁻¹ := by
  have ha' := zero_le_one.trans ha
  have hk' := zero_le_one.trans hk
  rw [← mul_assoc]
  have hh := ht (a*k) (one_le_mul_of_one_le_of_one_le ha hk)
  rw [Real.mul_rpow ha' hk'] at hh
  have he : a^(-(q/2)) ≤ (a^4)⁻¹ := by
    have h := Real.rpow_le_rpow_of_exponent_le ha
      (show -(q/2) ≤ -((4:ℕ):ℝ) by norm_num; linarith)
    rwa [Real.rpow_neg ha' (↑(4:ℕ):ℝ),Real.rpow_natCast] at h
  have hx := mul_le_mul hp he (Real.rpow_nonneg ha' _) (le_trans
    (mul_nonneg hπ (Real.rpow_nonneg hk' _)) hp)
  linarith

lemma fourth_change (hc : 0 < C) (ht : C^2 < t) :
    let a := Real.sqrt t / C
    1 ≤ a ∧ a*C = Real.sqrt t ∧
      (a^4)⁻¹ = (C^2)^2*t^(-2:ℝ) := by
  intro a
  have ht' := lt_of_le_of_lt (sq_nonneg _) ht
  have he : a*C = Real.sqrt t := div_mul_cancel₀ _ hc.ne'
  have hl : 1 ≤ a := (one_le_div hc).mpr ((Real.le_sqrt hc.le ht'.le).mpr ht.le)
  refine ⟨hl,he,?_⟩
  have hb : (a*C)^2 = t := by rw [he,Real.sq_sqrt ht'.le]
  rw [Real.rpow_neg ht'.le,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast,← hb]
  have ha := zero_lt_one.trans_le hl
  field_simp

end Chord

end TetrominoDeposition.Cell
