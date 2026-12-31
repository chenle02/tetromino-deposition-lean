/-
Le Chen. The score envelope, both scales and truncated moments. Book, Chapter 14. Physical
units at fixed positive α.
-/
module

public import TetrominoDeposition.Cell.ScoreEnvelopeTarget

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

lemma small_factor (hπ : 0 < π) (hp : 0 < p) (h : p ≤ π) (hq : 8 ≤ q) :
    let k := (p/π)^(-(2/q))
    1 ≤ k ∧ π*k^(-(q/2)) ≤ p ∧ p*k^2 = effectiveMass π q p := by
  intro k
  have hx := div_pos hp hπ
  have hq' : 0 < q := by linarith
  have hk : 1 ≤ k :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx ((div_le_one hπ).mpr h) (by
      exact neg_nonpos.mpr (by positivity))
  refine ⟨hk,?_,?_⟩
  · unfold k
    rw [← Real.rpow_mul hx.le,show -(2/q)*(-(q/2)) = 1 by field_simp,Real.rpow_one,
      mul_div_cancel₀ _ hπ.ne']
  rw [effectiveMass,ite_eq_left h,sub_eq_add_neg,Real.rpow_add hx,Real.rpow_one,
    ← mul_assoc,mul_div_cancel₀ _ hπ.ne']
  unfold k
  rw [← Real.rpow_natCast ((p/π)^(-(2/q))) 2,← Real.rpow_mul hx.le]
  congr 2
  push_cast
  ring

lemma choose_factor (hπ : 0 < π) (hp : 0 < p) (hq : 8 ≤ q) :
    ∃ k : ℝ, 1 ≤ k ∧ π*k^(-(q/2)) ≤ p ∧ p*k^2 = effectiveMass π q p := by
  by_cases h : p ≤ π
  · exact ⟨_,small_factor hπ hp h hq⟩
  exact ⟨1,le_rfl,by simpa using (le_of_not_ge h),by simp [effectiveMass,h]⟩

lemma mass_ge (hπ : 0 < π) (hp : 0 ≤ p) (hq : 8 ≤ q) :
    p ≤ effectiveMass π q p := by
  rcases hp.eq_or_lt with he|he
  · rw [← he,effectiveMass,ite_eq_left hπ.le]
    positivity
  obtain ⟨k,hk,_,heq⟩ := choose_factor hπ he hq
  rw [← heq]
  exact le_mul_of_one_le_right hp (one_le_pow₀ hk)

end Chord

end TetrominoDeposition.Cell
