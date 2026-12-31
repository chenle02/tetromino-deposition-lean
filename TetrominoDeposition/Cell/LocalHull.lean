/-
Le Chen. A measurable set of fields made local: the fields whose clocks in a box put almost
every exterior in the set. Used for the tests of one slab, Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.BoxRedraw
public import TetrominoDeposition.Cell.LocalCoverTarget

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Cell.BoxRedraw

open Graphical SpatialTest

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

/-- A local set D no more likely than T, which contains every field that almost
every exterior puts in T. -/
theorem local_hull (h : MarkedClocks α P N B) (S : Set ℤ) {a s : Time} (has : a ≤ s)
    {T : Set ClockField} (hT : MeasurableSet T) :
    ∃ D : Set ClockField, IsLocal (strip S a s) D ∧
      P {ω | clocksOf N B ω ∈ D} ≤ P {ω | clocksOf N B ω ∈ T} ∧
      ∀ y, (∀ᵐ ω ∂P, redraw S a s (clocksOf N B ω) y ∈ T) → y ∈ D := by
  have m := clocks_meas h
  let E : Set (Ω × (Observation → ℕ)) :=
    {p | join S a s (region (outside S a s) (clocksOf N B p.1),p.2) ∈ T}
  have hE : MeasurableSet E := by
    refine (join_meas S a s).comp ?_ hT
    exact (((region_meas _).comp m).comp measurable_fst).prodMk measurable_snd
  let g : (Observation → ℕ) → ℝ≥0∞ := fun z => P ((fun ω => (ω,z)) ⁻¹' E)
  have hg : Measurable g := measurable_measure_prodMk_right hE
  refine ⟨region (strip S a s) ⁻¹' {z | 1 ≤ g z},⟨_,measurableSet_le measurable_const hg,rfl⟩,
    ?_,fun y hy => ?_⟩
  · have mr : Measurable fun ω => region (strip S a s) (clocksOf N B ω) := (region_meas _).comp m
    have mk := mul_meas_ge_le_lintegral (μ := P) (hg.comp mr) 1
    rw [one_mul] at mk
    refine mk.trans (le_of_eq ?_)
    have mp : Measurable fun w : Ω × Ω => redraw S a s (clocksOf N B w.1) (clocksOf N B w.2) :=
      (redraw_meas S a s).comp ((m.comp measurable_fst).prodMk (m.comp measurable_snd))
    have e := congrArg (fun ν => ν T) (redraw_law h S has)
    simp only [Measure.map_apply mp hT, Measure.map_apply m hT] at e
    change _ = P (clocksOf N B ⁻¹' T)
    rw [← e, Measure.prod_apply_symm (mp hT)]
    rfl
  · change 1 ≤ P {ω | redraw S a s (clocksOf N B ω) y ∈ T}
    exact (prob_compl_eq_zero_iff₀ ((redraw_meas S a s).comp
      (m.prodMk measurable_const) hT).nullMeasurableSet).1 hy |>.ge

end TetrominoDeposition.Cell.BoxRedraw
