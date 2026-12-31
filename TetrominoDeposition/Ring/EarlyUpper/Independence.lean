/-
Le Chen. Readings of windows with disjoint projections are jointly independent. Book, Chapter
17 (FreshRegions).
-/
module

public import TetrominoDeposition.Ring.EarlyUpper.Regions
public import TetrominoDeposition.Cell.DisjointRegions

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Ring.EarlyUpper

open Graphical Lift Confined

/-- Any measurable readings of the local data of windows whose projections
are pairwise disjoint are jointly independent. -/
lemma readings_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {M : Ω → Cell.Bits} {α : unitInterval} (hm : MarkedClocks α P N M)
    {L : ℕ} [NeZero L] {ι : Type} (J : ι → Set ℤ)
    (hd : Pairwise fun i j => Disjoint (rep L '' J i) (rep L '' J j)) (s t : Time)
    (f : ι → (Cell.Observation → ℕ) → ℝ) (hf : ∀ i, Measurable (f i)) :
    iIndepFun (fun i ω => f i (localData (J i) s t (rep L) (N ω) (M ω))) P := by
  have hr := Cell.regions_independent (A := fun i => ringRegion L (J i) s t) hm
    (fun p i j hij => ringRegion_disjoint (hd hij) s t p)
  have hc := hr.comp (fun i => f i ∘ relabel L (J i)) (fun i => (hf i).comp (relabel_meas L (J i)))
  convert hc using 2 with i
  funext ω
  simp only [Function.comp_apply, Cell.clocksOf, localData_region]

end TetrominoDeposition.Ring.EarlyUpper
