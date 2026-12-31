/-
Le Chen. Exposure of either extreme with the whole observed history and exterior. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.FreshLimit

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

open Cell (AxisZ Tag RecordZ ClockField storeField stored clocksOf insertAt)
open Graphical (Time Counts)
variable {n : ℕ} {D : Fin n → Finset ℤ} {a t L u : ℝ} {z : Tag}
  {X Y : AxisZ} {x y f : RecordZ} {Z : ClockField} {E B : Set AxisZ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {β : Ω → Cell.Bits} {α : unitInterval}

open scoped ENNReal
variable {m : ℕ} {site : Fin m → ℤ} {r : Fin m → ℝ} {right : Bool}
  {T v : ℝ} {A F : Set AxisZ} {J : Test}

/-- Integrate separately on every event selecting one test. Neither
the existence of disjoint paths nor any good event is conditioned on. -/
theorem exposure (h : MarkedClocks α P N β) (cut : ∀ X, RegularAxis X → Cutting X)
    (v : ℝ) : Exposure ((P.map (stored N β)).prod (P.map (stored N β))) v := by
  intro T _ m _ site r right a t ha ht hT ι _ J hj
  choose E he using fun i => passing_reads (J i) v a t
  choose F hf using fun i => avoiding_reads (J i) v site r right (inner_band ha hT)
  refine ⟨E,F,fun i => ⟨he i,hf i⟩,fun A hA _ => ?_⟩
  exact (measure_iUnion_le _).trans (tsum_le_tsum fun i =>
    fresh_bound h cut ha ht hT (hj i) (he i) (hf i) (hA i))

end TetrominoDeposition.Shells.Selected
