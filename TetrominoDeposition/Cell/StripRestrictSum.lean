/-
Le Chen. Restriction of retained strip visits to a common event. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripRestrictRates

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Chord

namespace StripRestrict

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ι : Type} {J : Finset ι} {U : Set Ω} {B S R π C : ℝ}

lemma loss_sum (hR : 1 ≤ R) (hp : 0 ≤ π) (hc : 1 ≤ C)
    (hj : (J.card:ℝ) ≤ 3*R^12) {V : ι → Ω → ℝ}
    (hi : ∀ i ∈ J, Integrable (V i) P)
    (hl : ∀ i ∈ J, 2*B * (∫ ω in Uᶜ, V i ω ∂P) ≤ 32*(C+1)*S^2*π * R^(-(10000:ℝ))) :
    2*B * (∫ ω in Uᶜ, ∑ i ∈ J, V i ω ∂P) ≤
      96*(C+1)*R^(-(9988:ℝ))*S^2*π := by
  have hC : 0 < C := zero_lt_one.trans_le hc
  rw [integral_finsetSum _ (fun i h => (hi i h).integrableOn),Finset.mul_sum]
  exact (retained_sum hR hj (by positivity)
    (show (12:ℝ) + -10000 = -9988 by norm_num) hl).trans_eq (by ring)

lemma restrict_sum {V : ι → Ω → ℝ} {X Y : ι → ℝ} {e d : ℝ}
    (hu : NullMeasurableSet U P)
    (hi : ∀ i ∈ J, Integrable (V i) P)
    (hx : ∀ i ∈ J, X i ≤ 2*B * (∫ ω, V i ω ∂P) + Y i)
    (hy : ∑ i ∈ J, Y i ≤ e)
    (hd : 2*B * (∫ ω in Uᶜ, ∑ i ∈ J, V i ω ∂P) ≤ d) :
    ∑ i ∈ J, X i ≤ 2*B * (∫ ω in U, ∑ i ∈ J, V i ω ∂P) + e + d := by
  have h := Finset.sum_le_sum hx
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← integral_finsetSum _ hi,
    ← integral_add_compl₀ hu (integrable_finsetSum _ hi),mul_add] at h
  exact (h.trans (add_le_add (add_le_add le_rfl hd) hy)).trans_eq (by ring)

end StripRestrict

end TetrominoDeposition.Cell
