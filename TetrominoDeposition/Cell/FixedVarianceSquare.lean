/-
Le Chen. Variance and the physical scale at fixed fraction. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.FixedVarianceSites
public import TetrominoDeposition.Cell.FixedVarianceMoment

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace FixedVariance

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma dev_sq {X : Ω → ℝ} (hi : MemLp X 2 P) :
    (deviation P X)^2 ≤ variance X P := by
  let m := ∫ ω, X ω ∂P
  have ha : MemLp (fun ω => |X ω - m|) 2 P := (hi.sub (memLp_const m)).abs
  have hv := variance_nonneg (fun ω => |X ω - m|) P
  rw [variance_eq_sub ha, sub_nonneg] at hv
  rw [variance_eq_integral hi.aemeasurable]
  simp only [Pi.pow_apply, sq_abs] at hv
  exact hv

lemma square {X Y : Ω → ℝ} {v B c C : ℝ}
    (hx : Integrable X P) (hxy : Y =ᵐ[P] X) (hb : 0 < B) (hc : 0 < c)
    (hl : c * B ≤ deviation P X)
    (hi : Integrable (fun ω => (X ω - v)^2) P)
    (hu : (∫ ω, (X ω - v)^2 ∂P) ≤ C * B^2) :
    MemLp Y 2 P ∧ min c (c^2) * B^2 ≤ variance Y P ∧ variance Y P ≤ C * B^2 := by
  have h₂ := lift_second hx.aemeasurable hi
  rw [variance_congr hxy]
  refine ⟨MemLp.ae_eq hxy.symm h₂, ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_right (min_le_right c (c^2)) (sq_nonneg _)).trans ?_
    rw [← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) hl 2).trans (dev_sq h₂)
  · rw [← variance_sub_const hx.aestronglyMeasurable v]
    exact (variance_le_expectation_sq
      (hx.aestronglyMeasurable.sub aestronglyMeasurable_const)).trans hu

end FixedVariance

end TetrominoDeposition.Cell
