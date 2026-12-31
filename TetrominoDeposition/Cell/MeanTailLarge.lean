/-
Le Chen. The fourth moment and the two tails about the mean. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.MeanTailShift
public import TetrominoDeposition.Cell.TailOffMean

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace MeanTail

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F B : ℝ → ℝ} {X : Ω → ℝ} {L x m b A S q ε : ℝ}

lemma large (hB : Controlled B ε) (he : ε ≤ 1/2)
    (hs : 0 < S) (hr : B S = S) (ha : 1 ≤ A) (hq : 0 < q)
    (ht : ∀ y : ℝ, 0 < y → P.real {ω | y < |X ω-m|} ≤ (S/A^2/y)^q)
    (hx : 0 < x) :
    x*(P.real {ω | x < |X ω-m|})^(1/q)/B x ≤ A⁻¹ := by
  have ha' := zero_lt_one.trans_le ha
  have hl : 0 < S/A^2 := by positivity
  have hu := large_level hB he hs hr ha
  apply (div_le_iff₀ (zero_lt_one.trans_le (hB.lower x hx))).mpr
  rcases le_total x (S/A^2) with h|h
  · have hv := scaled hB hl (by positivity) hu (le_refl 1) hx (by simpa using h)
    rw [one_mul] at hv
    exact (trivial_tail P _ hx hq).trans hv
  have hw := Real.rpow_le_rpow measureReal_nonneg (ht x hx) (by positivity : 0 ≤ 1/q)
  rw [← Real.rpow_mul (by positivity : 0 ≤ S/A^2/x),mul_one_div_cancel hq.ne',
    Real.rpow_one] at hw
  calc
    _ ≤ x*(S/A^2/x) := by gcongr
    _ = S/A^2 := mul_div_cancel₀ _ hx.ne'
    _ ≤ _ := hu.trans (mul_le_mul_of_nonneg_left (hB.mono _ _ hl h) (by positivity))

lemma from_concentration {D t δ : ℝ} (hD : 1 ≤ D)
    (ha : 1 ≤ A) (hq : 0 < q) (ht : 1 ≤ t)
    (hc : 8*D^2*(q+1)*A^2 ≤ t^δ) (hs : t^((1:ℝ)/2+δ) ≤ S)
    (h : ∀ r : ℝ, 0 ≤ r → P.real {ω | r ≤ |X ω-m|} ≤
      2 * Real.exp (-(min (r^2 / (1+t)) r) / (4*D^2))) (hx : 0 < x) :
    P.real {ω | x < |X ω-m|} ≤ (S/A^2/x)^q := by
  have hp := zero_lt_one.trans_le ht
  have ha' := zero_lt_one.trans_le ha
  have hd := zero_lt_one.trans_le hD
  have hl : 8*D^2*(q+1)*Real.sqrt t ≤ S/A^2 := by
    apply (le_div_iff₀ (by positivity : 0 < A^2)).mpr
    rw [Real.rpow_add hp, ← Real.sqrt_eq_rpow] at hs
    exact (show _ ≤ Real.sqrt t * t^δ by
      linarith only [mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg t)]).trans hs
  have hr : 1 ≤ Real.sqrt t := by
    simpa using Real.sqrt_le_sqrt ht
  refine (tail_shifted hq hD ht hr (Real.sq_sqrt hp.le).ge le_rfl
    (sub_nonneg.mpr (le_refl m)) ?_ h hx).trans ?_
  · rw [sub_self,mul_zero]
    positivity
  · exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hl hx.le) hq.le

end MeanTail

end TetrominoDeposition.Cell
