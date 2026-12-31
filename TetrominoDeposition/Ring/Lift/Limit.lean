/-
Le Chen. A measurable representative of the line event and convergence of probabilities. Book,
Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Lift.Agreement
public import TetrominoDeposition.Ring.Lift.RingLaw
public import Mathlib.MeasureTheory.Integral.Indicator

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Lift

open Graphical

variable {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {N : S → Counts} {B : S → Cell.Bits} {α : unitInterval}

lemma event_limit (A : ℕ → Set S) (F : Set S) (hm : ∀ j, MeasurableSet (A j))
    (he : ∀ᵐ ω ∂P, ∀ᶠ j in atTop, ω ∈ A j ↔ ω ∈ F) :
    NullMeasurableSet F P ∧ Tendsto (fun j => P (A j)) atTop (𝓝 (P F)) := by
  have m := MeasurableSet.measurableSet_liminf hm
  have eq : liminf A atTop =ᵐ[P] F := by
    filter_upwards [he] with ω hω
    rw [mem_liminf_iff_eventually_mem]
    constructor
    · intro ha
      obtain ⟨j,hj,hf⟩ := (ha.and hω).exists
      exact hf.mp hj
    · exact fun hf => hω.mono fun _ h => h.mpr hf
  refine ⟨m.nullMeasurableSet.congr eq,?_⟩
  rw [← measure_congr eq]
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop m hm
  filter_upwards [he,eq] with ω hω e
  exact hω.mono fun _ hj => hj.trans e.symm

lemma line_limit (h : MarkedClocks α P N B) (L : ℕ) [NeZero L]
    (T : Time) (v : Visit) (a : ℝ) :
    NullMeasurableSet {ω | onLine T v a (N ω) (B ω)} P ∧
    Tendsto (fun j : ℕ => P {ω | onRing (2^j*L) T v a (N ω) (B ω)}) atTop
      (𝓝 (P {ω | onLine T v a (N ω) (B ω)})) := by
  let A := fun j : ℕ =>
    {ω | onRing (2^j*L) T v a (counters (2^j*L) (N ω)) (bits (2^j*L) (B ω))}
  let F := {ω | onLine T v a (N ω) (B ω)}
  have hm (j : ℕ) : MeasurableSet (A j) :=
    ring_event (period_inputs (2^j*L) h) (2^j*L) T v a
  have he : ∀ᵐ ω ∂P, ∀ᶠ j in atTop, ω ∈ A j ↔ ω ∈ F :=
    (depth_and_good (Cell.cell_inputs h).1).2.mono fun ω hn =>
      eventually_event L hn (B ω) T v a
  obtain ⟨hf,ht⟩ := event_limit A F hm he
  exact ⟨hf,ht.congr (fun j : ℕ => centre_law h (2^j*L) T v a)⟩

end TetrominoDeposition.Ring.Lift
