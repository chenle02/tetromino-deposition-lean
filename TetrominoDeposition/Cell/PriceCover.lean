/-
Le Chen. Spatial differences at a fixed positive sticky fraction. Book, Chapter 14. For the
competing sources used here, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.PriceLattice
public import TetrominoDeposition.Cell.PriceEnvelope
public import TetrominoDeposition.Cell.MeanBand

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped Topology Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {T : Time} {u b c d r x K L J C : ℝ} {m n j : ℕ} {y : ℤ}

def paidPrice (N : Ω → Counts) (B : Ω → Bits) (T : Time) (u : ℝ)
    (G : Set Ω) (j : ℕ) (i : ℤ) : Set Ω :=
  {ω | sameInput (N ω) (B ω) T j u ∧ ω ∈ G ∧
    0 < (i:ℝ)/2-diffScore N B T j u ω ∧ (i:ℝ)/2-diffScore N B T j u ω ≤ 1/2}

lemma small_tail {X : Ω → ℝ} (hi : Integrable X P) (hJ : (∫ ω, |X ω| ∂P) ≤ J) :
    P.real {ω | 8*J+1 < |X ω|} ≤ 1/8 := by
  have hp := le_trans (integral_nonneg fun _ => abs_nonneg _) hJ
  exact absolute_tail hi (by positivity) (by linarith)

lemma prices_covered (h : MarkedClocks α P N B) {G : Set Ω} (hG : P.real Gᶜ ≤ 1/8)
    (hm : P.real {ω | ¬sameInput (N ω) (B ω) T j u} ≤ 1/4)
    (hJ : siteSpread P N B T u j ≤ J) :
    1/2 ≤ ∑ i ∈ priceMesh J, P.real (paidPrice N B T u G j i) := by
  let X := diffScore N B T j u
  let A := {ω | ¬sameInput (N ω) (B ω) T j u}
  let D := {ω | 8*J+1 < |X ω|}
  let H := paidPrice N B T u G j
  let E := ⋃ i ∈ priceMesh J, H i
  have hs : univ ⊆ (A ∪ Gᶜ) ∪ D ∪ E := by
    intro ω _
    by_cases ha : ω ∈ A
    · exact .inl (.inl (.inl ha))
    by_cases hg : ω ∈ G
    · by_cases hd : ω ∈ D
      · exact .inl (.inr hd)
      obtain ⟨i,hi,hx⟩ := mesh_covers (le_of_not_gt (show ¬8*J+1 < |X ω| from hd))
      exact .inr (mem_iUnion₂.mpr ⟨i,hi,not_not.mp ha,hg,hx⟩)
    exact .inl (.inl (.inr hg))
  have hd : P.real D ≤ 1/8 := small_tail (diff_mean h T j u).1 hJ
  have he : P.real E ≤ ∑ i ∈ priceMesh J, P.real (H i) := measureReal_biUnion_finset_le _ _
  have h' := (measureReal_mono (μ:=P) hs).trans (measureReal_union_le _ _)
  rw [probReal_univ] at h'
  change P.real A ≤ 1/4 at hm
  change 1/2 ≤ ∑ i ∈ priceMesh J, P.real (H i)
  linarith [measureReal_union_le (μ:=P) (A ∪ Gᶜ) D,measureReal_union_le (μ:=P) A Gᶜ]

end Competition

end TetrominoDeposition.Cell
