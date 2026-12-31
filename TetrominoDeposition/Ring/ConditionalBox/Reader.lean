/-
Le Chen. The local reader and null measurability for all subintervals. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalBox.ReaderGrid
public import TetrominoDeposition.Ring.ConfinedLaw.LocalLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Box

open Graphical Confined

lemma box_reader (J : Set ℤ) (s t : Time) (hst : s ≤ t) (v d E : ℝ) (hv : 0 ≤ v) :
    ∃ H : Set (Cell.Observation → ℕ), MeasurableSet H ∧
      ∀ n m, regular n → (localData J s t id n m ∈ H ↔ allSubintervals J s t v d E n m) :=
  ⟨_,gridTest_meas J s t v d E,gridTest_iff J s t hst v d E hv⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Cell.Bits} {α : unitInterval}

lemma box_null (h : MarkedClocks α P N M) (J : Set ℤ) (s t : Time) (hst : s ≤ t)
    (v d E : ℝ) (hv : 0 ≤ v) :
    NullMeasurableSet {ω | ¬ allSubintervals J s t v d E (N ω) (M ω)} P := by
  obtain ⟨H,hm,he⟩ := box_reader J s t hst v d E hv
  have mx : Measurable (fun ω => localData J s t id (N ω) (M ω)) :=
    (localData_meas J s t id).comp (h.1.1.prodMk h.2.1)
  apply (mx hm.compl).nullMeasurableSet.congr
  filter_upwards [regular_ae h.1] with ω hn
  exact not_congr (he _ _ hn)

end TetrominoDeposition.Ring.Box
