/-
Le Chen. A gain at an integer tie, with a price interval for tilts. Book, Chapters 13 and 14.
For the comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by
Scott Armstrong. -/
module

public import TetrominoDeposition.Cell.SettledMargin
public import TetrominoDeposition.Cell.UniformTieSet

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped ENNReal Topology Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {n : Counts} {w : List Launch} {T : Time} {r m q : ℕ}
  {u b δ c M : ℝ} {i j y : ℤ} {e : Bool} {A D : List Letter}

lemma pays_on (h : MarkedClocks α P N B) (hT : 2 ≤ T) (hy : 1 ≤ y)
    (hu : 0 ≤ u) (hd : 0 < δ) (hr : c ≤ pairFactor α (sliceWidth T) m)
    {G : Set Ω} (hg : ∀ ω ∈ G, smallWindows (N ω) T (sourceRadius T) m ∧
      2*cellSearch (N ω) 0 T 0 + 1 ≤ sourceRadius T)
    {E : Set Ω} (he : ∀ ω ∈ E,
      let X := diffScore N B T y u ω
      sameInput (N ω) (B ω) T y u ∧ ω ∈ G ∧
        0 ≤ b-X ∧ b-X ≤ 1-δ ∧ (b-X = 0 → u = 0)) :
    δ * c * P.real E ≤ hinge P N B T (y+1) u b - hinge P N B T y u b := by
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hd.le)
    measureReal_nonneg).trans (pay_line h hT hy u b hd (sourceRadius T) m ?_)
  filter_upwards [search_event h.1] with ω hω hw
  obtain ⟨hx,hw,hp⟩ := he ω hw
  obtain ⟨hs,hl⟩ := hg ω hw
  filter_upwards [line_margin (b:=b) hω.1 (B ω) T hy hu hd hx hp] with q hq
  exact ⟨hq.1,near_word hω.1 hω.2 hy (B ω) T q hl hq.1.1 hq.2,hs⟩

lemma pays_at_tie (h : MarkedClocks α P N B) (hT : 2 ≤ T) (hy : 1 ≤ y)
    (hr : c ≤ pairFactor α (sliceWidth T) m)
    {G : Set Ω} (hg : ∀ ω ∈ G, smallWindows (N ω) T (sourceRadius T) m ∧
      2*cellSearch (N ω) 0 T 0 + 1 ≤ sourceRadius T)
    (a : ℤ) :
    c * P.real {ω | diffScore N B T y 0 ω = a ∧ sameInput (N ω) (B ω) T y 0 ∧ ω ∈ G} ≤
      hinge P N B T (y+1) 0 a - hinge P N B T y 0 a := by
  rw [← one_mul c]
  refine pays_on h hT hy le_rfl zero_lt_one hr hg ?_
  rintro ω ⟨ha,hx,hw⟩
  exact ⟨hx,hw,by simp [ha]⟩

end Competition

end TetrominoDeposition.Cell
