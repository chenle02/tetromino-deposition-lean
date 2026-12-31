/-
Le Chen. One maximizing path and avoidance of moving strips. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.AvoidBest

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {F : ℤ → Set Time} {n : Counts} {b : Bits} {T s t r : Time}
  {y c : ℤ} {top : Bool} {l : List ℤ} {u : ℝ} {X Y : Counts × Bits}

lemma avoid_path_meas (T : Time) (u : ℝ) (l : List ℤ) :
    MeasurableSet {x | avoidPath T u x = l} :=
  avoid_pick_meas T u (F:=fun _ => ∅) (fun _ => ordConnected_empty) id [] l

lemma avoid_visit_meas (hf : ∀ z, OrdConnected (F z)) (T : Time) (u : ℝ) :
    MeasurableSet {x | avoidPath T u x ∉ avoidFamily T F x} := by
  have he : {x | avoidPath T u x ∉ avoidFamily T F x} =
      {x | ∃ l, avoidPath T u x = l ∧ l ∉ avoidFamily T F x} := by
    ext x
    simp
  rw [he]
  exact test_exists fun l => (avoid_path_meas T u l).inter (avoid_family_meas T hf l).compl

lemma avoid_ramp_meas (hf : ∀ z, OrdConnected (F z)) (T : Time) (u : ℝ)
    (side : Bool) (m z q : ℝ) :
    Measurable (fun p : (Counts × Bits) × ℝ =>
      avoidRamp u side m z q p.2 (avoidBest T u F p.1)) := by
  have hm (k : Option (List ℤ)) :
      Measurable (fun p : (Counts × Bits) × ℝ => avoidRamp u side m z q p.2 k) := by
    cases k with
    | none =>
      cases side
      · exact measurable_snd
      exact measurable_snd.max measurable_const
    | some l => exact measurable_snd.max measurable_const
  intro S hS
  change MeasurableSet {p : (Counts × Bits) × ℝ |
    avoidRamp u side m z q p.2 (avoidBest T u F p.1) ∈ S}
  have he : {p : (Counts × Bits) × ℝ | avoidRamp u side m z q p.2 (avoidBest T u F p.1) ∈ S} =
      {p : (Counts × Bits) × ℝ | ∃ k, avoidBest T u F p.1 = k ∧
        avoidRamp u side m z q p.2 k ∈ S} := by
    ext p
    simp
  rw [he]
  exact test_exists fun k => (measurable_fst (avoid_pick_meas T u hf some none k)).inter (hm k hS)

end Chord

end TetrominoDeposition.Cell
