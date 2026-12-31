/-
Le Chen. The fourth moment and the two tails about the mean. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.MeanTailTarget
public import TetrominoDeposition.Cell.EnvelopeGrowth

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace MeanTail

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F B : ℝ → ℝ} {X : Ω → ℝ} {L x m b A S q ε : ℝ}

lemma eighth (hB : Controlled B ε) (he : ε ≤ 1/2)
    (hs : 0 < S) (hr : B S = S) (ha : 1 ≤ A) (hq : 16 ≤ q)
    (hx : S/A ≤ x) :
    (B x/(A*x))^q ≤ (S/A/x)^8 := by
  have ha' := zero_lt_one.trans_le ha
  have hl : 0 < S/A := by positivity
  have hx' := hl.trans_le hx
  let k := x/(S/A)
  have hk : 1 ≤ k := (one_le_div hl).mpr hx
  have hk' := zero_lt_one.trans_le hk
  have hbase : B x/(A*x) ≤ k^(ε-1) := by
    rw [Real.rpow_sub hk',Real.rpow_one]
    have h := hB.growth (S/A) k hl hk
    rw [show k*(S/A) = x from div_mul_cancel₀ _ hl.ne'] at h
    have hh := hB.mono (S/A) S hl (div_le_self hs.le ha)
    rw [hr] at hh
    calc
      _ ≤ (k^ε*S)/(A*x) := by gcongr; exact h.trans (by gcongr)
      _ = _ := by unfold k; field_simp
  have hb := zero_lt_one.trans_le (hB.lower x hx')
  calc
    _ ≤ (k^(ε-1))^q := Real.rpow_le_rpow (by positivity) hbase (by linarith)
    _ = k^((ε-1)*q) := (Real.rpow_mul hk'.le _ _).symm
    _ ≤ k^(-(8:ℝ)) := Real.rpow_le_rpow_of_exponent_le hk (by nlinarith)
    _ = _ := by
      rw [Real.rpow_neg hk'.le, show (8:ℝ) = (↑(8:ℕ):ℝ) by norm_num,
        Real.rpow_natCast, ← inv_pow]
      simp [k,inv_div]

end MeanTail

end TetrominoDeposition.Cell
