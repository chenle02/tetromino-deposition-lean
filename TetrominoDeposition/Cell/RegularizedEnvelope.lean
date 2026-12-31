/-
Le Chen. The score envelope, both scales and truncated moments. Book, Chapter 14. Physical
units at fixed positive α.
-/
module

public import TetrominoDeposition.Cell.TimeAllowance
public import TetrominoDeposition.Cell.RegularizedTime

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {v : ℝ → ℝ} {a w x y s r δ τ q C K D R : ℝ} {t : Time}

lemma change_constant (hH : H.Valid) (hK : 1 ≤ K) : TailParameters.Valid { H with K := K } :=
  ⟨hK,hH.hζ,hH.hζ',hH.hδ,hH.hτ,hH.hε,hH.room⟩

lemma envelope_long (hH : H.Valid) (hs : 1 ≤ s) (hw : |w| < a)
    (hC : C ≤ H.K*H.ζ) (v : ℝ → ℝ) (x : ℝ) :
    C*longScale H.δ s ≤ envelope H v a w s x := by
  have hp := zero_lt_one.trans_le hs
  have he : 1 ≤ (edgeDist a w)^(-H.τ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (lt_min zero_lt_one (sub_pos.mpr hw))
      (min_le_left _ _) (neg_nonpos.mpr hH.hτ.le)
  have hd := zero_lt_one.trans_le (long_one hH.hδ hs)
  refine le_trans (mul_le_mul_of_nonneg_right hC hd.le) ?_
  refine le_trans ?_ (le_mul_of_one_le_right (zero_le_one.trans (amplitude_ge hH hw hs))
    (Real.one_le_rpow (le_max_left 1 (width v a s w x)) hH.hε.le))
  refine le_trans ?_ (le_mul_of_one_le_right (zero_le_one.trans
    (one_le_mul_of_one_le_of_one_le hH.hK (duration_ge hH hs))) he)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg hp.le _))
    (zero_le_one.trans hH.hK)

end Chord

end TetrominoDeposition.Cell
