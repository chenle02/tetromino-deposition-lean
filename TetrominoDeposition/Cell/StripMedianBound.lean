/-
Le Chen. The conditional lower median and independent strip replacement. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripMedianTarget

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

/-- A nonnegative integrand dominates a on at least half the space. -/
lemma half_mass_bound {Y : Ω → ℝ} {E : Set Ω} (he : MeasurableSet E)
    (hh : 1/2 ≤ P.real E) (ha : 0 ≤ a) (hy : Integrable Y P)
    (hn : ∀ ω, 0 ≤ Y ω) (hle : ∀ ω ∈ E, a ≤ Y ω) :
    a ≤ 2 * ∫ ω, Y ω ∂P := by
  have ht : (∫ ω, E.indicator (fun _ => a) ω ∂P) ≤ ∫ ω, Y ω ∂P := by
    apply integral_mono ((integrable_const _).indicator he) hy
    intro ω
    by_cases hw : ω ∈ E
    · rw [indicator_of_mem hw]
      exact hle ω hw
    rw [indicator_of_notMem hw]
    exact hn ω
  rw [integral_indicator he,setIntegral_const,smul_eq_mul] at ht
  linarith only [ht,mul_le_mul_of_nonneg_right hh ha]

lemma lower_half_square (hx : Measurable X) (hm : isMedian P X m)
    (hi : Integrable (fun ω => X ω ^ 2) P) :
    m ^ 2 ≤ 2 * ∫ ω, X ω ^ 2 ∂P := by
  rcases le_total 0 m with h|h
  · apply half_mass_bound (measurableSet_le measurable_const hx) hm.2
      (sq_nonneg _) hi (fun _ => sq_nonneg _)
    intro ω hw
    exact pow_le_pow_left₀ h hw _
  apply half_mass_bound (measurableSet_le hx measurable_const) hm.1
    (sq_nonneg _) hi (fun _ => sq_nonneg _)
  intro ω hw
  simpa only [neg_sq] using pow_le_pow_left₀ (neg_nonneg.mpr h)
    (neg_le_neg (show X ω ≤ m from hw)) 2

end Chord

end TetrominoDeposition.Cell
