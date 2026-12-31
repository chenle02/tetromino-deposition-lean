/-
Le Chen. A uniform second moment from the two score tails. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.FixedVarianceMoment

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Cell.PhysicalExcess

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma tail_square {K C F c : ℝ} (hK : 0 < K) (hC : 0 < C) (hF : 0 < F) (hc : 0 < c) :
    ∃ L : ℝ, 0 < L ∧ ∀ Y : Ω → ℝ, Integrable Y P →
      (∀ z : ℝ, 1 ≤ z → P.real {ω | z*K < Y ω} ≤ C * Real.exp (-z)) →
      (∀ z : ℝ, 1 ≤ z → P.real {ω | Y ω < -(z*K)} ≤ F * Real.exp (-(c*z))) →
      MemLp Y 2 P ∧ (∫ ω, (Y ω)^2 ∂P) ≤ L^2 := by
  let d := min 1 c
  have hd : 0 < d := lt_min zero_lt_one hc
  have hw := zero_lt_one.trans_le (FixedVariance.weight_one (C+F) d)
  let R := 2 * FixedVariance.weight (C+F) d * K^2
  have hR : 0 < R := by unfold R; positivity
  refine ⟨Real.sqrt R, Real.sqrt_pos.mpr hR, ?_⟩
  intro Y hi hu hl
  have tails (z : ℝ) (hz : 1 ≤ z) :
      P.real {ω | z*K < |Y ω|} ≤ (C+F)*Real.exp (-(d*z)) := by
    have hn := zero_le_one.trans hz
    have h₁ : d*z ≤ z := (mul_le_mul_of_nonneg_right (min_le_left 1 c) hn).trans_eq (one_mul _)
    have h₂ : d*z ≤ c*z := mul_le_mul_of_nonneg_right (min_le_right 1 c) hn
    rw [add_mul]
    refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
      ((add_le_add (hu z hz) (hl z hz)).trans
        (add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg h₁)) hC.le)
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg h₂)) hF.le))))
    intro ω hω
    change z*K < Y ω ∨ Y ω < -(z*K)
    rcases lt_abs.mp (show z*K < |Y ω| from hω) with h|h
    · exact Or.inl h
    · exact Or.inr (by linarith only [h])
  obtain ⟨h₂,he⟩ := FixedVariance.second hi.aemeasurable (add_pos hC hF) hd hK tails
  rw [Real.sq_sqrt hR.le]
  exact ⟨(memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr h₂,he⟩

end TetrominoDeposition.Cell.PhysicalExcess
