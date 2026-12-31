/-
Le Chen. Sites and paths for the extension. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.ExtensionGridScales
public import TetrominoDeposition.Cell.ExtensionGridPower
public import TetrominoDeposition.Cell.ExtensionGridRange
public import TetrominoDeposition.Cell.PrescribedSites

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical ExtensionGrid

universe v

theorem extensionGrid : ExtensionGrid.{v} := by
  intro η hη h₁
  filter_upwards [ExtensionGrid.period η] with H hH
  intro q α hα Ω _ P _ N M hm g a c ha hc h₂ h₃
  have h₀ : 204000 ≤ (H:ℝ) := by linarith only [hH.1]
  have hq : 8 ≤ q := (moment_large (K:=1) (ζ:=1) h₀).1
  have hv := cell_convex hm
  have he := cell_even hm
  filter_upwards [ExtensionGrid.cutoff g a (periodRatio H) hη,
    prescribed α hα Ω P N M hm a c q ha hc hq h₂ h₃] with X ht hP
  intro T s hT hs K ζ hk hz hz' h hu u ν hw _ S W
  subst X
  have ho := range_order hH.1 hk hz hz'
  obtain ⟨hρ,hl,hh,z,hy⟩ := ExtensionGrid.geometry (ν:=ν) hv he hH.1 hH.2 hη h₁
    hs ht.1 ht.2.2 hk hz hz' hw
  obtain ⟨h₄,h₅,h₆⟩ := short_time ht.1.time ht.2.1 h₁ hs
  refine ⟨z,?_⟩
  intro y x
  obtain ⟨i,hi,hi'⟩ := hy x
  refine ⟨i,hi,hi',?_⟩
  intro k h₇ h₈ D
  obtain ⟨h₉,h₁₀,h₁₁,h₁₂,h₁₃⟩ := prescribed_range ht.1.time hl hh h₇ h₈
  obtain ⟨hd,hb⟩ := hP h ho.valid ho.tau ho.piece hu 0 s u (k*S) S hw.1
    hρ h₄ h₅ h₉ h₁₀ h₁₁ h₁₂ h₁₃ x (y i) hi'
  obtain ⟨hn,hb'⟩ := expense ho hv he hw.1 h₆ h₇
  refine ⟨hd,hb.trans ?_⟩
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hn hb' (by linarith only [hq] : 0 ≤ q)) (by norm_num)) _

end TetrominoDeposition.Cell
