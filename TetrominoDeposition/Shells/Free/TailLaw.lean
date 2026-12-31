/-
Le Chen. Association on each finite rectangle and probability under spatial exhaustion.
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Free.TailBoxes
public import TetrominoDeposition.Shells.Free.TailLocal

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Free

open MeasureTheory
open scoped ENNReal

open Cell (AxisZ)
open Variables (Scales)
open Diameter (ClockLaw Region)

namespace Tail

variable {S : Scales} {rate s : ℝ} {μ : Measure AxisZ} {F : Set AxisZ}

lemma boxed [IsProbabilityMeasure μ] (hc : ∀ X, RegularAxis X → Cutting X)
    (hclock : ClockLaw μ) (hr : 0 < rate) (hs : 0 < s) (hb : 0 < S.B s)
    (v a : ℝ) (z i j : ℤ) (hF : MeasurableSet F) (hinc : ∀ D : Region, D.Increasing F)
    (t : ℝ≥0∞) (n : ℕ) :
    μ {X | t < clipped S v rate a s z i j (box n) X} * μ F ≤
      μ ({X | t < clipped S v rate a s z i j (box n) X} ∩ F) := by
  let D := Region.mk a (a+s) (box n)
  let E := {X | t < clipped S v rate a s z i j (box n) X}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (clipped_meas ..)
  have hl : D.Local (fun X => X ∈ E) := by
    intro X Y hx hy he
    exact congrArg (fun w => t < w) (clipped_local S v rate a s z i j (box n) X Y hx hy he)
  have hi := clipped_increasing hc hr hb v a z i j (box n) t D
  have h := hclock.association D (lt_add_of_pos_right a hs) (box_finite n)
    E F hE hF hl hi (hinc D)
  have h' := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul measureReal_nonneg,ofReal_measureReal,ofReal_measureReal,
    ofReal_measureReal] at h'
  exact h'

lemma measure_exhaust {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → AxisZ}
    (hf : MeasurePreserving f P μ) (hg : ∀ᵐ ω ∂P, RegularAxis (f ω))
    (S : Scales) (v rate a s : ℝ) (z i j : ℤ) (t : ℝ≥0∞) :
    μ {X | t < clipped S v rate a s z i j univ X} =
      ⨆ n : ℕ, μ {X | t < clipped S v rate a s z i j (box n) X} := by
  let E := fun n => {X | t < clipped S v rate a s z i j (box n) X}
  have hm : Monotone E := fun _ _ h _ hh => lt_clipped_mono (box_mono h) hh
  have hu : MeasurableSet (⋃ n, E n) :=
    MeasurableSet.iUnion fun _ => measurableSet_lt measurable_const (clipped_meas ..)
  have ht := measurableSet_lt (measurable_const (a := t))
    (clipped_meas S v rate a s z i j univ)
  refine Eq.trans ?_ (hm.measure_iUnion (μ := μ))
  rw [← hf.measure_preimage ht.nullMeasurableSet,← hf.measure_preimage hu.nullMeasurableSet]
  apply measure_congr
  filter_upwards [hg] with ω hx
  change t < clipped S v rate a s z i j univ (f ω) ↔ f ω ∈ ⋃ n, E n
  rw [mem_iUnion]
  exact exhaust hx

end Tail

end TetrominoDeposition.Shells.Free
