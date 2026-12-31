/-
Le Chen. The fourth moment and the two tails about the mean. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.MeanTailPower

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace MeanTail

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F B : ℝ → ℝ} {X : Ω → ℝ} {L x m b A S q ε : ℝ}

lemma scaled {D k : ℝ} (hB : Controlled B ε) (hl : 0 < L)
    (hd : 0 ≤ D) (hu : L ≤ D*B L) (hk : 1 ≤ k) (hx : 0 < x)
    (ht : x ≤ k*L) : x ≤ k*D*B x := by
  have hb := zero_lt_one.trans_le (hB.lower x hx)
  rcases le_total x L with h|h
  · have hr := (one_le_div hx).mpr h
    have hg := hB.growth x (L/x) hx hr
    rw [div_mul_cancel₀ L hx.ne'] at hg
    have he := (Real.rpow_le_rpow_of_exponent_le hr hB.sublinear.le).trans_eq
      (Real.rpow_one _)
    have ht' := hu.trans (mul_le_mul_of_nonneg_left
      (hg.trans (mul_le_mul_of_nonneg_right he hb.le)) hd)
    have ha : x ≤ D*B x := by
      apply le_of_mul_le_mul_left _ hl
      calc
        L*x ≤ D*(L/x*B x)*x := by gcongr
        _ = L*(D*B x) := by field_simp
    rw [mul_assoc]
    exact ha.trans (le_mul_of_one_le_left (by positivity) hk)
  · rw [mul_assoc]
    have hk' := zero_le_one.trans hk
    exact ht.trans (mul_le_mul_of_nonneg_left
      (hu.trans (mul_le_mul_of_nonneg_left (hB.mono L x hl h) hd)) hk')

lemma small_level (hB : Controlled B ε) (hs : 0 < S) (hr : B S = S) (ha : 1 ≤ A) :
    S/A ≤ A^(-1+ε)*B (S/A) := by
  have hp := zero_lt_one.trans_le ha
  have hg := hB.growth (S/A) A (by positivity) ha
  rw [mul_div_cancel₀ _ hp.ne',hr] at hg
  rw [Real.rpow_add hp,Real.rpow_neg_one, mul_assoc,div_eq_inv_mul]
  rw [div_eq_inv_mul] at hg
  exact mul_le_mul_of_nonneg_left hg (by positivity)

lemma large_level (hB : Controlled B ε) (he : ε ≤ 1/2)
    (hs : 0 < S) (hr : B S = S) (ha : 1 ≤ A) :
    S/A^2 ≤ A⁻¹*B (S/A^2) := by
  have hp := zero_lt_one.trans_le ha
  have hw : 1 ≤ A^2 := one_le_pow₀ ha
  have hl : 0 < S/A^2 := by positivity
  have hg := hB.growth (S/A^2) (A^2) hl hw
  rw [mul_div_cancel₀ _ (by positivity : A^2 ≠ 0),hr] at hg
  have hm : (A^2)^ε ≤ A := by
    rw [← Real.rpow_two,← Real.rpow_mul hp.le]
    exact (Real.rpow_le_rpow_of_exponent_le ha (by linarith : 2*ε ≤ 1)).trans_eq
      (Real.rpow_one _)
  have hb := zero_lt_one.trans_le (hB.lower _ hl)
  have ht := hg.trans (mul_le_mul_of_nonneg_right hm hb.le)
  field_simp
  exact ht

end MeanTail

end TetrominoDeposition.Cell
