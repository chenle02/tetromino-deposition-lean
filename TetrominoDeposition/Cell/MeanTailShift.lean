/-
Le Chen. The fourth moment and the two tails about the mean. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.MeanTailThreshold

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace MeanTail

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F B : ℝ → ℝ} {X : Ω → ℝ} {L x m b A S q ε : ℝ}

lemma trivial_tail (P : Measure Ω) [IsProbabilityMeasure P] (s : Set Ω)
    (hx : 0 < x) (hq : 0 < q) : x*(P.real s)^(1/q) ≤ x :=
  mul_le_of_le_one_right hx.le (Real.rpow_le_one measureReal_nonneg
    ((measureReal_mono (subset_univ _)).trans_eq probReal_univ) (by positivity))

lemma moved (hB : Controlled B ε) (hs : 0 < S) (hr : B S = S)
    (ha : 1 ≤ A) (he : 0 ≤ ε) (hq : 0 < q)
    (ht : ∀ y : ℝ, 0 < y → y*(P.real {ω | y < |X ω-b|})^(1/q)/B y ≤ A⁻¹)
    (hm : |m-b| ≤ 3*(S/A)) (hx : 0 < x) :
    x*(P.real {ω | x < |X ω-m|})^(1/q)/B x ≤ 10*A^(-1+ε) := by
  have hb := zero_lt_one.trans_le (hB.lower x hx)
  have hp := zero_lt_one.trans_le ha
  by_cases h : x ≤ 10*(S/A)
  · apply (div_le_iff₀ hb).mpr
    exact (trivial_tail P _ hx hq).trans
      (scaled hB (by positivity) (by positivity) (small_level hB hs hr ha) (by norm_num) hx h)
  have ht' := (div_le_iff₀ (zero_lt_one.trans_le (hB.lower (x/2) (by positivity)))).mp
    (ht (x/2) (by positivity))
  have hi : P.real {ω | x < |X ω-m|} ≤ P.real {ω | x/2 < |X ω-b|} := by
    refine measureReal_mono ?_ (measure_ne_top P _)
    intro ω hw
    change x < |X ω-m| at hw
    change x/2 < |X ω-b|
    linarith only [hw,hm,h,hx,abs_sub_le (X ω) b m,abs_sub_comm b m]
  have hhalf := zero_lt_one.trans_le (hB.lower (x/2) (by positivity))
  have hh := hB.mono (x/2) x (by positivity) (by linarith)
  have hg : A⁻¹ ≤ A^(-1+ε) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le ha (by linarith)
  apply (div_le_iff₀ hb).mpr
  calc
    _ ≤ x*(P.real {ω | x/2 < |X ω-b|})^(1/q) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow measureReal_nonneg hi (by positivity)) hx.le
    _ ≤ 2*A⁻¹*B (x/2) := by linarith only [ht']
    _ ≤ _ := by gcongr; norm_num

end MeanTail

end TetrominoDeposition.Cell
