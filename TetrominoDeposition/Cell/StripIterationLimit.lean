/-
Le Chen. Control the loss against the exponential scale. Book, Chapter 14 L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripIterationSum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripIteration

lemma small {D C : ℝ} (hd : 1 ≤ D) (hc : 1 ≤ C) :
    ∀ᶠ H : ℕ in atTop,
      let A := base H
      let q := momentOrder H
      200*q^2*A^4*(C*A^(-(10:ℝ))+4*D*A^(-(96:ℝ))) < 1 := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 20
    (by norm_num : 1 < (2:ℝ))).const_mul (200*(C+4*D))
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with H h
  intro A q
  have ha : 1 ≤ A := by
    rw [show A = (2:ℝ)^H from Real.rpow_natCast _ _]
    exact one_le_pow₀ (by norm_num)
  have ha' := zero_lt_one.trans_le ha
  have hd' := zero_le_one.trans hd
  have hc' := zero_le_one.trans hc
  have hb : A^(-(96:ℝ)) ≤ A^(-(10:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le ha (by norm_num)
  have he : A^4*A^(-(10:ℝ)) ≤ A⁻¹ := by
    have he' : A^4 = A^(4:ℝ) := by norm_cast
    rw [he',← Real.rpow_add ha',← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le ha (by norm_num)
  calc
    _ ≤ 200*q^2*A^4*(C*A^(-(10:ℝ))+4*D*A^(-(10:ℝ))) := by gcongr
    _ = 200*(C+4*D)*q^2*(A^4*A^(-(10:ℝ))) := by ring
    _ ≤ 200*(C+4*D)*q^2*A⁻¹ := by gcongr
    _ = 200*(C+4*D)*((H:ℝ)^20/(2:ℝ)^H) := by
      rw [show A = (2:ℝ)^H from Real.rpow_natCast _ _]
      unfold q momentOrder
      ring
    _ < 1 := h

end StripIteration

end TetrominoDeposition.Cell
