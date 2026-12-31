/-
Le Chen. Exterior cancellation and the cost of one strip visit. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripCancelIntegral
public import TetrominoDeposition.Cell.StripCenter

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

lemma strip_row_version (he : ∀ᵐ p ∂μ.prod μ, J (takeRows S p.1 p.2) = J p.1) :
    rowMean μ S J =ᵐ[μ] J := by
  filter_upwards [Measure.ae_ae_of_ae_prod he] with x hx
  change (∫ y, J (takeRows S x y) ∂μ) = J x
  rw [integral_congr_ae (show (fun y => J (takeRows S x y)) =ᵐ[μ] fun _ => J x from hx)]
  simp

lemma strip_pair_zero (hi : iIndepFun wholeRow μ) (hv : Measurable V)
    (hb : ∀ᵐ x ∂μ, |V x| ≤ 2*B) (hj : Integrable J μ)
    (hk : rowMean μ (inStrip W i)ᶜ J =ᵐ[μ] J) :
    pairing μ J (stripDiff μ W V i) = 0 := by
  have ht := strip_test (W:=W) (i:=i) hi hv hb (rowMean_int hi _ hj)
    (rowMean_sees μ _ J)
  refine Eq.trans ?_ ht
  apply integral_congr_ae
  filter_upwards [hk] with x hx
  rw [hx]

omit [IsProbabilityMeasure μ] in
lemma strip_pair_sub {D : Catalogue → ℝ} (hd : Measurable D) (hb : ∀ᵐ x ∂μ, |D x| ≤ 4*B)
    (hg : Integrable G μ) (hj : Integrable J μ) (hz : pairing μ J D = 0) :
    pairing μ G D = pairing μ (G-J) D := by
  unfold pairing at *
  simp only [Pi.sub_apply,sub_mul]
  rw [integral_sub (strip_product_int hg hd hb) (strip_product_int hj hd hb),hz,sub_zero]

end Chord

end TetrominoDeposition.Cell
