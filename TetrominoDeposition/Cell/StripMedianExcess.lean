/-
Le Chen. The conditional lower median and independent strip replacement. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripMedianBound

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → ℝ} {m a B : ℝ}

lemma median_excess_integrable {Y : Ω → ℝ} (hx : Integrable X P)
    (hy : Integrable Y P) (B : ℝ) :
    Integrable (fun ω => max (|X ω - Y ω| - B) 0) P :=
  (((hx.sub hy).abs).sub (integrable_const B)).sup (integrable_const 0)

/-- Fix the original observation. The opposite closed half-line of
the fresh score has mass at least a half, including any median atom. -/
lemma median_excess_point (hx : Measurable X) (hm : isMedian P X m)
    (a B : ℝ) (hi : Integrable (fun ω => max (|a - X ω| - B) 0) P) :
    max (|a - m| - B) 0 ≤ 2 * ∫ ω, max (|a - X ω| - B) 0 ∂P := by
  rcases le_total m a with h|h
  · apply half_mass_bound (measurableSet_le hx measurable_const) hm.1
      (le_max_right _ _) hi (fun _ => le_max_right _ _)
    intro ω hw
    have hu := sub_le_sub_left (show X ω ≤ m from hw) a
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact max_le_max (sub_le_sub_right (hu.trans (le_abs_self _)) B) le_rfl
  apply half_mass_bound (measurableSet_le measurable_const hx) hm.2
    (le_max_right _ _) hi (fun _ => le_max_right _ _)
  intro ω hw
  rw [abs_sub_comm a m,abs_of_nonneg (sub_nonneg.mpr h),abs_sub_comm a (X ω)]
  have hu := sub_le_sub_right (show m ≤ X ω from hw) a
  exact max_le_max (sub_le_sub_right (hu.trans (le_abs_self _)) B) le_rfl

end Chord

end TetrominoDeposition.Cell
