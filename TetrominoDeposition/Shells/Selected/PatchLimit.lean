/-
Le Chen. Count the distinct observed patterns and pass to fine partitions. Book, Chapter
16.
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Continuity

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Shells.Selected

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {M : Measure Ω} {μ : Measure X} {g : Ω → X}

lemma patch_limit (hg : MeasurePreserving g M μ) (A : Set X) (ha : MeasurableSet A)
    (U : ℕ → Set X) (hu : ∀ n, MeasurableSet (U n)) (b : ℝ≥0∞)
    (hb : ∀ᶠ n in atTop, μ (U n) ≤ b)
    (h : ∀ᵐ ω ∂M, g ω ∈ A → ∀ᶠ n in atTop, g ω ∈ U n) :
    μ A ≤ b := by
  let F (n : ℕ) := {ω | ∀ k ≥ n, g ω ∈ U k}
  have hm : Monotone F := fun _ _ h _ hω k hk => hω k (h.trans hk)
  have hs : M (g ⁻¹' A) ≤ M (⋃ n, F n) := by
    apply measure_mono_ae
    filter_upwards [h] with ω hω ha'
    exact mem_iUnion.mpr (eventually_atTop.1 (hω ha'))
  rw [← hg.measure_preimage ha.nullMeasurableSet]
  refine hs.trans ?_
  rw [hm.measure_iUnion]
  refine iSup_le fun n => ?_
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop n).and hb).exists
  rw [← hg.measure_preimage (hu k).nullMeasurableSet] at hk'
  exact (measure_mono (show F n ⊆ g ⁻¹' U k from fun _ hω => hω k hk)).trans hk'

lemma patch_tsum (hg : MeasurePreserving g M μ) {ι : Type} [Countable ι]
    (A : Set X) (ha : MeasurableSet A) (D : ι → Set X) (hd : ∀ i, MeasurableSet (D i))
    (hs : ∀ i, D i ⊆ A)
    (hh : ∀ᵐ ω ∂M, ∀ i j, g ω ∈ D i → g ω ∈ D j → i = j) :
    ∑' i, μ (D i) ≤ μ A := by
  let F (i : ι) := g ⁻¹' D i
  have hp : Pairwise (AEDisjoint M on F) := by
    intro i j hij
    refine measure_mono_null_ae ?_ (measure_empty (μ := M))
    filter_upwards [hh] with ω hω hw
    exact (hij (hω i j hw.1 hw.2)).elim
  have hm (i) : NullMeasurableSet (F i) M := (hg.measurable (hd i)).nullMeasurableSet
  calc
    _ = ∑' i, M (F i) := tsum_congr fun i =>
      (hg.measure_preimage (hd i).nullMeasurableSet).symm
    _ = M (⋃ i, F i) := (measure_iUnion₀ hp hm).symm
    _ ≤ M (g ⁻¹' A) := measure_mono (iUnion_subset fun i => preimage_mono (hs i))
    _ = _ := hg.measure_preimage ha.nullMeasurableSet

end TetrominoDeposition.Shells.Selected
