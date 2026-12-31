/-
Le Chen. Exterior cancellation and the cost of one strip visit. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripCancelWeight
public import TetrominoDeposition.Cell.StripCancelPair
public import TetrominoDeposition.Cell.StripMedianCompare

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {μ : Measure Catalogue} [IsProbabilityMeasure μ]
  {G V J m : Catalogue → ℝ} {S : Set ℤ} {E : Set Catalogue} {B : ℝ}
  {W : ℕ} {i : ℤ} {R : Catalogue → Counts × Bits}
  {T : Time} {F : ℤ → Set Time} {side : Bool} {u c z q : ℝ}

lemma strip_visit_weight (hi : iIndepFun wholeRow μ) (hB : 0 ≤ B)
    (hg : Measurable G) (hl : MemLp G 2 μ) (hv : Measurable V)
    (hb : ∀ᵐ x ∂μ, |V x| ≤ 2*B) (he : MeasurableSet E) (hj : Integrable J μ)
    (W : ℕ) (i : ℤ) :
    let S := (inStrip W i)ᶜ
    let D := stripDiff μ W V i
    let L := fun x => max (|G x - rowLower μ S G x| - B) 0
    let H := fun p : Catalogue × Catalogue =>
      max (|G p.1 - G (takeRows S p.1 p.2)| - B) 0
    pairing μ G D = pairing μ (G-J) D →
    (∀ᵐ x ∂μ, (0 < G x - J x → x ∈ E) ∧
      max (G x - J x - 2*B) 0 ≤ L x ∧ max (J x - G x) 0 ≤ L x) →
    ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
      |w * pairing μ G D| ≤
        2*B*w * (∫ x in E, |D x| ∂μ) + 8*B * ∫ p, H p ∂μ.prod μ := by
  intro S D L H hz hp w hw hw'
  obtain ⟨hiL,_,_,hc⟩ := rowLower_compare hi S hg hl B
  have hn : 0 ≤ ∫ x, L x ∂μ := integral_nonneg fun _ => le_max_right _ _
  rw [hz]
  exact strip_weight_bound hB hw hw' hn hc
    (strip_cost_integral hB he (hl.integrable one_le_two) hj hiL
      (stripDiff_meas μ W hv i) (stripDiff_bound hi W hb i) hp)

end Chord

end TetrominoDeposition.Cell
