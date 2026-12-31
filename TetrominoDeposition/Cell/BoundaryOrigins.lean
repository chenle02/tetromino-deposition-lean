/-
Le Chen. First shared maximizing site in two backward searches. Book, Chapters 13, 14 and 15.
The comparison follows an idea that Chapter 13 credits to the Hexagon preprint contributed by Scott
Armstrong. -/
module

public import TetrominoDeposition.Cell.OppositeOrigins

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped Topology Classical

variable {Y V : Pair} {Z : Board} {p : Race} {h : Profile ℝ}
  {i j k y : ℤ} {e : Bool} {x r s a δ : ℝ} {w : List Launch}

lemma origins.sides {l r : ℤ} (ho : origins Y l r s δ) (hg : ∀ j, onGrid a (Y.right j))
    (ha : Aligned Y V k) (hd : 0 ≤ δ) (hd' : δ < 1) : l ≤ k ∧ k < r := by
  obtain ⟨hl,hr,he,hf⟩ := ho
  have hm := hg r
  rw [hf] at hm hr
  rw [he] at hl
  have hl' : Y.right l < Y.left l := by rw [he]; exact grid_gap (hg l) hm hd' hr
  have hr' : Y.left r < Y.right r := by
    rw [hf]
    exact hl.trans_le (WithBot.coe_le_coe.mpr (le_add_of_nonneg_right hd))
  constructor
  · apply le_of_not_gt
    intro e
    have h := (ha.2 l e).score_eq
    exact hl'.not_ge ((le_max_left _ _).trans_eq h)
  · exact lt_of_not_ge fun e => hr'.not_ge (ha.1 r e).1

lemma origins.boundary (hm : j = i-1 ∨ j = i+1)
    (ho : origins Y i j s δ ∨ origins Y j i s δ)
    (hg : ∀ j, onGrid a (Y.right j)) (ha : Aligned Y V k)
    (hd : 0 ≤ δ) (hd' : δ < 1) :
    (i = k ∧ j = k+1 ∨ i = k+1 ∧ j = k) ∧ origins Y k (k+1) s δ := by
  rcases ho with ho|ho
  · obtain ⟨h₁,h₂⟩ := ho.sides hg ha hd hd'
    have e : i = k := by omega
    have f : j = k+1 := by omega
    exact ⟨Or.inl ⟨e,f⟩,by simpa only [e,f] using ho⟩
  · obtain ⟨h₁,h₂⟩ := ho.sides hg ha hd hd'
    have e : i = k+1 := by omega
    have f : j = k := by omega
    exact ⟨Or.inr ⟨e,f⟩,by simpa only [e,f] using ho⟩

lemma origins.scores (ho : origins Y k (k+1) s δ) (ha : Aligned Y V k) :
    score Y k = (s:Value) ∧ score Y (k+1) = ((s+δ:ℝ):Value) :=
  ⟨(ha.1 k le_rfl).score_eq.trans ho.2.2.1,
    (ha.2 (k+1) (by omega)).score_eq.trans ho.2.2.2⟩

end Competition

end TetrominoDeposition.Cell
