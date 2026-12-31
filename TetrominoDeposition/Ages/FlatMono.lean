/-
Le Chen. Common constants for the flat ratios and power bounds. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.Gap

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ages.Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
  {cap ζ A c C d D ξ q : ℝ}

lemma FlatRatios.mono (h : X.FlatRatios cap ζ A c C) (hc : d ≤ c) (hC : C ≤ D)
    (hH : ∀ t, 1 ≤ t → 0 ≤ X.slope 0 (1/8) cap t) :
    X.FlatRatios cap ζ A d D := by
  intro t ht T hT
  obtain ⟨hl,hu,hw,hv,hs,he⟩ := h t ht T hT
  have ht₀ := zero_le_one.trans ht
  have hr := div_nonneg (ht₀.trans hT) ht₀
  exact ⟨hl,hu.trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hr _)),
    (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hr _)).trans hw,
    hv.trans (mul_le_mul_of_nonneg_right hC hr),
    hs.trans (mul_le_mul_of_nonneg_right hC (hH t ht)),he⟩

lemma SpeedGap.mono (h : X.SpeedGap cap ξ q c C) (hc : d ≤ c) (hC : C ≤ D) :
    X.SpeedGap cap ξ q d D :=
  ⟨fun t ht => (h.1 t ht).trans
    (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (zero_le_one.trans ht) _)),
   fun b hb => (mul_le_mul_of_nonneg_right hc
    (Real.rpow_nonneg (abs_nonneg b) _)).trans (h.2 b hb)⟩

end TetrominoDeposition.Ages.Diagram
