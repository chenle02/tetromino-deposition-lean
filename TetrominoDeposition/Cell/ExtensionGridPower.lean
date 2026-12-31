/-
Le Chen. Sites and paths for the extension. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.ExtensionGridTarget
public import TetrominoDeposition.Cell.RangeOrder
public import TetrominoDeposition.Cell.ScaleRatiosClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace ExtensionGrid

variable {g : ℝ → ℝ} {h : TailParameters} {a u q R A L : ℝ}

lemma expense {k : ℝ} (ho : RangeOrder h q R A)
    (hv : ConvexOn ℝ univ g) (he : ∀ y, g (-y) = g y)
    (hu : |u| < a) (ht : 1 ≤ L) (hk : 1 ≤ k) :
    let S := heightScale h g a u L 1
    0 ≤ pieceBound h g a u L (k*S) S ∧
    pieceBound h g a u L (k*S) S ≤ 1026000*k^(-1+h.ε) := by
  intro S
  have hb := envelope_controlled ho.valid hv he hu ht
  obtain ⟨hs,hr⟩ := root_exists hb (le_refl 1)
  have hs' : 0 < S := zero_lt_one.trans_le hs
  have hp := zero_lt_one.trans_le hk
  have hw : S/(k*S) ≤ 1 := (div_le_one (by positivity)).mpr
    (le_mul_of_one_le_left hs'.le hk)
  have hi : (1+S/(k*S))^(h.τ+h.ε) ≤ 2 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by
      exact le_add_of_nonneg_right (by positivity)) ho.tau).trans ?_
    rw [Real.rpow_one]
    linarith
  have hd : envelope h g a u L S = S := by
    rw [one_mul] at hr
    exact hr.symm
  have ht' : envelope h g a u L (k*S)/(k*S) ≤ k^(-1+h.ε) := by
    have hg := hb.growth S k hs' hk
    rw [hd] at hg
    calc
      _ ≤ k^h.ε*S/(k*S) := div_le_div_of_nonneg_right hg (by positivity)
      _ = _ := by rw [Real.rpow_add hp,Real.rpow_neg_one]; field_simp
  have hg : 0 < envelope h g a u L (k*S) :=
    zero_lt_one.trans_le (hb.lower (k*S) (by positivity))
  unfold pieceBound
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ 513000*k^(-1+h.ε)*2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left ht' (by norm_num)) hi
        (by positivity) (by positivity)
    _ = _ := by ring

end ExtensionGrid

end TetrominoDeposition.Cell
