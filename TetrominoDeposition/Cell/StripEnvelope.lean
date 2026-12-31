/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.RangeFactors

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C L R ν Z A U Y : ℝ}

variable {J W η ρ z₀ : ℝ}

lemma strip_envelope (ho : RangeOrder H q R A) (hb : |b| < a)
    (hs : rangeSlope v a b L h R w)
    (hη : 0 < η) (hx : 0 < X) (hl : X ≤ L)
    (hD : 1 ≤ width v a X w e) (hW : 1 ≤ width v a L b h)
    (hwidth : width v a X w e ≤ R^6*(η*width v a L b h)) :
    envelope H v a w X e ≤
      4*η^H.ε*(X/L)^((1:ℝ)/2-H.δ)*envelope H v a b L h := by
  have hL := hx.trans_le hl
  have h₁ := (duration_change ho.valid hL (div_pos hx hL) ((div_le_one hL).mpr hl)).2
  rw [div_mul_cancel₀ _ hL.ne'] at h₁
  have h₂ := range_edge_factor ho hb hs
  have h₃ := range_width_factor ho hη hD hW hwidth
  have hk := zero_lt_one.trans_le ho.valid.hK
  have hz := ho.valid.hζ
  have h₄ : 0 ≤ durationFactor H L := by unfold durationFactor; positivity
  have h₅ := edge_pos hb
  have h₆ := edge_pos hs.1
  have h₇ := zero_lt_one.trans_le (lifted_one v a w X e)
  have h₈ := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h₁ hk.le) h₂
    (Real.rpow_nonneg h₆.le _) (by positivity)) h₃ (Real.rpow_nonneg h₇.le _) (by positivity)
  rw [envelope_form,envelope_form]
  unfold amplitude
  exact h₈.trans_eq (by ring)

end Chord

end TetrominoDeposition.Cell
