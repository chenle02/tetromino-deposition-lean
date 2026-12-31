/-
Le Chen. Exterior cancellation and the cost of one strip visit. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripCancelPoint
public import TetrominoDeposition.Cell.StripCancelExterior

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

omit [IsProbabilityMeasure μ] in
lemma strip_avoid_bounds (hr : ∀ᵐ x ∂μ, good (R x).1 ∧ exactDepth (R x).1)
    (hg : ∀ᵐ x ∂μ, G x = rampTail side c z q (recordScore T u ((R x).1,marks (R x).2)))
    (F : ℤ → Set Time) (m : Catalogue → ℝ) (B : ℝ) :
    let J := fun x => avoidRamp u side c z q (m x - B) (avoidBest T u F (R x))
    let E := {x | avoidPath T u (R x) ∉ avoidFamily T F (R x)}
    let L := fun x => max (|G x - m x| - B) 0
    ∀ᵐ x ∂μ, |J x| ≤ |m x - B| + |G x| ∧
      (0 < G x - J x → x ∈ E) ∧
      max (G x - J x - 2*B) 0 ≤ L x ∧ max (J x - G x) 0 ≤ L x := by
  intro J E L
  filter_upwards [hr,hg] with x hx h
  have ht := avoid_compare (X:=R x) T u F side c z q hx.1 hx.2 (m x - B)
  dsimp only at ht
  rw [← h] at ht
  refine ⟨strip_floor_abs ht.1 ht.2.1,strip_residual ht.1 ht.2.1 ?_⟩
  exact fun hn => ht.2.2 (not_not.mp hn)

lemma strip_avoid_int (hj : Measurable J) (hg : Integrable G μ) (hm : Integrable m μ)
    (hb : ∀ᵐ x ∂μ, |J x| ≤ |m x - B| + |G x|) : Integrable J μ := by
  apply (((hm.sub (integrable_const B)).abs).add hg.abs).mono' hj.aestronglyMeasurable
  simpa only [Real.norm_eq_abs,Pi.add_apply,Pi.sub_apply] using hb

end Chord

end TetrominoDeposition.Cell
