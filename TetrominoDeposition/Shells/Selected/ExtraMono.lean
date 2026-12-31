/-
Le Chen. Monotonicity on the fresh positive half. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.ExtraDrop
public import TetrominoDeposition.Shells.Selected.PatchSample
public import TetrominoDeposition.Cell.UpPair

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

lemma quiet_half (hx : GoodHalf x) :
    ∀ᵐ u ∂(volume.restrict (Ioi (0:ℝ))), ∀ z, ¬ HalfJump x u.toNNReal z := by
  have h : ∀ᵐ u ∂(volume.restrict (Ioi (0:ℝ))),
      u ∉ Set.range (fun j : Diameter.Occurrence => j.stamp (x,x)) := by
    exact ae_restrict_of_ae (ae_iff.mpr (by
      simp only [not_not]
      exact (Set.countable_range _).measure_zero volume))
  filter_upwards [ae_restrict_mem measurableSet_Ioi,h] with u hu hh z hz
  obtain ⟨j,_,he,_⟩ := Diameter.occurrence_of_launch (hx.axis hx) ((half_launch hu).mpr hz)
  exact hh ⟨j,he⟩

def fresh (f : RecordZ) (E : Set AxisZ) : Set ClockField :=
  {Z | (storeField Z,f) ∈ E}

def patched (a L : ℝ) (D : Fin n → Finset ℤ) (x f : RecordZ) (B : Set AxisZ) : Set ClockField :=
  {Z | ((swapBand a L D (x,storeField Z)).1,f) ∈ B}

lemma fresh_up (h : MarkedClocks α P N β) (hf : GoodHalf f) (he : Rises E) :
    Cell.MonotoneByInsertion P α (clocksOf N β) true (fresh f E) := by
  intro p _
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  filter_upwards [good_half_ae h,half_quiet_ae h u.toNNReal] with ω hω hq
  exact extra_rise (z := p) he hω hf hu hq

lemma patched_down (h : MarkedClocks α P N β) (hf : GoodHalf f) (ha : 0 ≤ a)
    (hL : 0 ≤ L) (hd : Decreases a L D B)
    (hs : ∀ᵐ ω ∂P, SafePair x (stored N β ω)) :
    Cell.MonotoneByInsertion P α (clocksOf N β) true (patched a L D x f B)ᶜ := by
  intro p _
  obtain ⟨ω,hω⟩ := hs.exists
  filter_upwards [ae_restrict_mem measurableSet_Ioi,quiet_half hω.1] with u hu hq
  filter_upwards [hs,half_quiet_ae h u.toNNReal] with v hv hy
  exact fun h₁ h₂ => h₁ (extra_drop (z := p) hd ha hL hv hf hu hq hy h₂)

end TetrominoDeposition.Shells.Selected
