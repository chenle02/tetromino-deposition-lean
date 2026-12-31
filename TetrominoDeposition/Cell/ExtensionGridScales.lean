/-
Le Chen. Sites and paths for the extension. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.ExtensionGridBounds
public import TetrominoDeposition.Cell.ExtensionGridSites
public import TetrominoDeposition.Cell.RelevantScalesClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace ExtensionGrid

variable {g : ℝ → ℝ} {a u ν L η X : ℝ}

lemma geometry {H K ζ : ℝ} (hv : ConvexOn ℝ univ g) (he : ∀ y, g (-y) = g y)
    (hH : 2040000 ≤ H) (hr : 1/η ≤ periodRatio H) (hη : 0 < η) (h₁ : η ≤ 1)
    (hl : L = η*X) (ht : RangeCutoff g a (periodRatio H) X)
    (h8 : 8*a ≤ tp X 499) (hk : 1 ≤ K) (hz : 0 < ζ) (hz' : ζ ≤ 1)
    (hu : Relevant (powers H K ζ) g a u X 1) :
    let h := powers H K ζ
    let S := heightScale h g a u L 1
    let W := widthScale h g a u
    X^(-(3:ℝ)/1000) ≤ edgeDist a u ∧
    tp X 499 ≤ S ∧ S ≤ tp X 502 ∧
    ∃ z : ℤ, let y := fun j : ℤ => z+j*⌈W L 1/4⌉
      ∀ x : ℤ, ∃ i : ℤ,
        |(i:ℝ)| ≤ (8/η)*(1+|(x:ℝ)-ν*X|/W X 1) ∧
        tiltLoss g a L ((x:ℝ)-y i) u ≤ S := by
  intro h S W
  have ho := range_order hH hk hz hz'
  obtain ⟨hI,hx⟩ := interval ht.time hr hη h₁ hl
  have ha := (abs_nonneg _).trans_lt hu.1
  have h₀ : 204000 ≤ H := by linarith
  obtain ⟨hb,hg⟩ := numericalScales H K ζ h₀ hk hz hz' g hv he a u X hu.1 ht.time ht.tiny 1 le_rfl
  have hL := (hb L hI).1
  obtain ⟨h₂,h₃,_,hf⟩ := hg hu
  obtain ⟨h₄,h₅,h₆,_⟩ := hf L hI
  have hs : 0 < S := (tp_pos ht.time 499).trans_le h₄
  have hw : 8 ≤ W L 1 := ((le_div_iff₀ ha).mpr (h8.trans h₄)).trans h₆
  have hp := zero_lt_one.trans_le ht.time
  have hd := scale_width_pos ho.valid hv he hu.1 ht.time (le_refl 1)
  have hm := (envelope_ratios ho.valid hv he hu.1 hL (le_refl 1) hx).2.2.1
  rw [show L/X = η by rw [hl,mul_div_cancel_right₀ _ hp.ne']] at hm
  refine ⟨(Real.rpow_le_rpow_of_exponent_le ht.time (by norm_num :
    -(3:ℝ)/1000 ≤ -(1:ℝ)/2000)).trans (h₂.trans h₃),h₄,h₅,?_⟩
  exact sites hv he hu.1 (zero_lt_one.trans_le hL) hs hw hd hη h₁
    ((le_div_iff₀ hd).mp hm) (ν*X)

end ExtensionGrid

end TetrominoDeposition.Cell
