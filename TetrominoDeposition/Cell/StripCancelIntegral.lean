/-
Le Chen. Exterior cancellation and the cost of one strip visit. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripCancelCost

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G J L D : Ω → ℝ} {E : Set Ω} {B : ℝ}

omit [IsProbabilityMeasure P] in
lemma strip_product_int (hg : Integrable G P) (hd : Measurable D)
    (hb : ∀ᵐ x ∂P, |D x| ≤ 4*B) : Integrable (fun x => G x * D x) P :=
  hg.mul_bdd hd.aestronglyMeasurable (c:=4*B) (by simpa only [Real.norm_eq_abs] using hb)

lemma strip_cost_integral (hB : 0 ≤ B) (he : MeasurableSet E)
    (hg : Integrable G P) (hj : Integrable J P) (hl : Integrable L P)
    (hd : Measurable D) (hb : ∀ᵐ x ∂P, |D x| ≤ 4*B)
    (hp : ∀ᵐ x ∂P, (0 < G x - J x → x ∈ E) ∧
      max (G x - J x - 2*B) 0 ≤ L x ∧ max (J x - G x) 0 ≤ L x) :
    |pairing P (G-J) D| ≤ 2*B * (∫ x in E, |D x| ∂P) + 4*B * ∫ x, L x ∂P := by
  have hD : Integrable D P := (integrable_const (4*B)).mono' hd.aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using hb)
  have hi := strip_product_int (hg.sub hj) hd hb
  rw [← integral_indicator he,← integral_const_mul,← integral_const_mul,
    ← integral_add ((hD.abs.indicator he).const_mul _) (hl.const_mul _)]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae hi.abs
    (((hD.abs.indicator he).const_mul _).add (hl.const_mul _)) ?_)
  filter_upwards [hb,hp] with x hx ht
  exact strip_cost_point hB hx ht.1 ht.2.1 ht.2.2

end Chord

end TetrominoDeposition.Cell
