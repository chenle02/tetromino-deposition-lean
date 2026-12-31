/-
Le Chen. Association of the local exponential maximum with increasing tests. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Free.TailLaw

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Free

open MeasureTheory
open scoped ENNReal

open Cell (AxisZ)
open Variables (Scales)
open Diameter (Region ClockLaw)
open Tail (clipped clipped_meas clipped_local clipped_value measure_exhaust boxed lt_clipped_mono)

/-- No locality is needed of the second event. The first is exhausted
by tests for success in finite boxes before using the clock law. -/
lemma tails {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure AxisZ} {f : Ω → AxisZ} {S : Scales} {v rate s : ℝ}
    (hf : MeasurePreserving f P μ) (hg : ∀ᵐ ω ∂P, RegularAxis (f ω))
    (hc : ∀ X, RegularAxis X → Cutting X) (hclock : ClockLaw μ)
    (hv : 0 ≤ v) (hr : 0 < rate) (hs : 0 < s) (hb : 0 < S.B s)
    (a : ℝ) (z i j : ℤ) :
    ∃ V : AxisZ → ℝ≥0∞, Measurable V ∧ (Region.mk a (a+s) univ).Local V ∧
      (∀ X, RegularAxis X → V X = value S v rate a s z i j X) ∧
      ∀ F : Set AxisZ, MeasurableSet F → (∀ D : Region, D.Increasing F) →
      ∀ t : ℝ≥0∞, μ {X | t < V X} * μ F ≤ μ ({X | t < V X} ∩ F) := by
  have : IsProbabilityMeasure μ :=
    hf.map_eq ▸ (Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable).mpr inferInstance
  refine ⟨clipped S v rate a s z i j univ,clipped_meas ..,
    clipped_local S v rate a s z i j univ,
    fun X hx => clipped_value hx (hc X hx) hv hr hs hb a z i j,?_⟩
  intro F hF hinc t
  rw [measure_exhaust hf hg,ENNReal.iSup_mul]
  refine iSup_le fun n => (boxed hc hclock hr hs hb v a z i j hF hinc t n).trans ?_
  apply measure_mono
  exact fun X h => ⟨lt_clipped_mono (subset_univ _) h.1,h.2⟩

end TetrominoDeposition.Shells.Free
