/-
Le Chen. The finite event and reindexing of its probability. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Lift.Period
public import TetrominoDeposition.Ring.SplitRanks

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Lift

open Graphical

variable {S : Type*} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    {N : S → Counts} {B : S → Cell.Bits} {α : unitInterval}

local instance wordSpace (M : ℕ) : MeasurableSpace (List (Letter M)) := ⊤
local instance wordSingleton (M : ℕ) : MeasurableSingletonClass (List (Letter M)) :=
  ⟨fun _ => trivial⟩

lemma letter_meas (M : ℕ) [NeZero M] (k : ℕ) :
    Measurable (fun p : Counts × Cell.Bits => letter M p.1 p.2 k) :=
  (measurable_of_countable (fun a : Sources M => (a.1,Cell.cell a.2))).comp
    ((measurable_pi_apply k).comp (colourRanks_meas M))

lemma prefix_meas (M : ℕ) [NeZero M] (k : ℕ) :
    Measurable (fun p : Counts × Cell.Bits => (List.range k).map (letter M p.1 p.2)) := by
  induction k with
  | zero =>
    simp only [List.range_zero,List.map_nil]
    exact measurable_const
  | succ k ih =>
    simp only [List.range_succ,List.map_append,List.map_singleton]
    exact (measurable_of_countable (fun p : List (Letter M) × Letter M => p.1 ++ [p.2])).comp
      (ih.prodMk (letter_meas M k))

lemma ring_set (M : ℕ) [NeZero M] (T : Time) (v : Visit) (a : ℝ) :
    MeasurableSet {p : Counts × Cell.Bits | onRing M T v a p.1 p.2} := by
  let f := fun k (p : Counts × Cell.Bits) => (List.range k).map (letter M p.1 p.2)
  have mf : Measurable (uncurry f) := measurable_from_prod_countable_right (prefix_meas M)
  have mk : Measurable (fun p : Counts × Cell.Bits => total (sites M p.1) T) :=
    (measurable_pi_apply T).comp ((total_meas M).comp ((sites_meas M).comp measurable_fst))
  exact (mf.comp (mk.prodMk measurable_id)) (to_countable {w | wins (some v) 0 0 a w}).measurableSet

omit [IsProbabilityMeasure P] in
lemma ring_event (h : MarkedClocks α P N B) (M : ℕ) [NeZero M]
    (T : Time) (v : Visit) (a : ℝ) :
    MeasurableSet {ω | onRing M T v a (N ω) (B ω)} := by
  have hm : Measurable (fun ω => (N ω,B ω)) := h.1.1.prodMk h.2.1
  simpa only [preimage_ofPred_eq] using (ring_set M T v a).preimage hm

lemma centre_law (h : MarkedClocks α P N B) (M : ℕ) [NeZero M]
    (T : Time) (v : Visit) (a : ℝ) :
    P {ω | onRing M T v a (counters M (N ω)) (bits M (B ω))} =
    P {ω | onRing M T v a (N ω) (B ω)} := by
  simpa only [preimage_ofPred_eq,comp_apply] using
    (Cell.input_law (period_inputs M h) h).measure_mem_eq (ring_set M T v a)

end TetrominoDeposition.Ring.Lift
