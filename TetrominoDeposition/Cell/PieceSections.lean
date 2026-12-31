/-
Le Chen. Variance contributions under subdivision of a time interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.SeparatedPieces

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {T t s d l u h : Time} {i j k n : ℕ}
  {a w x y z p c A C S Y π : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}

variable {Z : Ω × Ω' → ℝ}

lemma section_two (hz : MemLp Z 2 (P.prod Q)) :
    ∀ᵐ x ∂P, MemLp (fun y => Z (x,y)) 2 Q := by
  filter_upwards [(hz.integrable one_le_two).prod_right_ae,hz.integrable_sq.prod_right_ae]
    with x h h'
  exact (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mpr h'

lemma average_two (hz : MemLp Z 2 (P.prod Q)) :
    MemLp (fun x => ∫ y, Z (x,y) ∂Q) 2 P := by
  have hi := (hz.integrable one_le_two).integral_prod_left
  have ha := hi.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq ha).mpr ?_
  refine hz.integrable_sq.integral_prod_left.mono' ((ha.aemeasurable.pow_const (2:ℕ)).aestronglyMeasurable) ?_
  filter_upwards [section_two hz] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h := variance_nonneg (fun y => Z (x,y)) Q
  rw [variance_eq_sub hx] at h
  exact sub_nonneg.mp h

omit [IsProbabilityMeasure P] in
lemma section_congr {Z' : Ω × Ω' → ℝ} (he : Z =ᵐ[P.prod Q] Z') :
    (fun x => ∫ y, Z (x,y) ∂Q) =ᵐ[P] (fun x => ∫ y, Z' (x,y) ∂Q) := by
  filter_upwards [Measure.ae_ae_of_ae_prod he] with x hx
  exact integral_congr_ae hx

end Chord

end TetrominoDeposition.Cell
