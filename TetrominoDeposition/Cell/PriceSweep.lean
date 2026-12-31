/-
Le Chen. Spatial differences at a fixed positive sticky fraction. Book, Chapter 14. For the
competing sources used here, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.PriceCover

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

def sweep (P : Measure Ω) (N : Ω → Counts) (B : Ω → Bits)
    (T : Time) (u J : ℝ) (j : ℕ) :=
  ∑ i ∈ priceMesh J, hinge P N B T j u ((i:ℝ)/2)

lemma sweep_upper (h : MarkedClocks α P N B) (T : Time) (u : ℝ) (n : ℕ) :
    let J := siteSpread P N B T u n
    sweep P N B T u J n - sweep P N B T u J 1 ≤ 35*(1+J)*J := by
  intro J
  have hp : 0 ≤ J := spread_nonneg _ _ _ _ _ _
  unfold sweep
  rw [← Finset.sum_sub_distrib]
  refine le_trans (b:=∑ _i ∈ priceMesh J, J) ?_ ?_
  · refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨_,ha⟩ := price_envelope h T u ((i:ℝ)/2) n
    obtain ⟨hb,_⟩ := price_envelope h T u ((i:ℝ)/2) 1
    unfold J
    linarith
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (mesh_size hp) hp

def strictPays (P : Measure Ω) (N : Ω → Counts) (B : Ω → Bits) (G : Set Ω)
    (T : Time) (u r : ℝ) :=
  ∀ j : ℕ, 1 ≤ j → ∀ i : ℤ, (1/2)*r*P.real (paidPrice N B T u G j i) ≤
    hinge P N B T (j+1) u ((i:ℝ)/2) - hinge P N B T j u ((i:ℝ)/2)

lemma sweep_step (h : MarkedClocks α P N B) {G : Set Ω} (hG : P.real Gᶜ ≤ 1/8)
    (hm : P.real {ω | ¬sameInput (N ω) (B ω) T j u} ≤ 1/4)
    (hJ : siteSpread P N B T u j ≤ J) (hj : 1 ≤ j)
    (hr : 0 ≤ r) (hp : strictPays P N B G T u r) :
    r/4 ≤ sweep P N B T u J (j+1) - sweep P N B T u J j := by
  have hh := prices_covered h hG hm hJ
  unfold sweep
  rw [← Finset.sum_sub_distrib]
  push_cast
  have he := mul_le_mul_of_nonneg_left hh (show 0 ≤ (1/2)*r by positivity)
  rw [Finset.mul_sum] at he
  exact le_trans (by linarith : r/4 ≤ (1/2)*r*(1/2)) (he.trans
    (Finset.sum_le_sum fun i _ => hp j hj i))

end Competition

end TetrominoDeposition.Cell
