/-
Le Chen. Chronological decisions in a finite box of candidate launches. Book, Chapter 13.
-/
module

public import TetrominoDeposition.Cell.BoxTests

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention

variable {p : ParentHistory} {n : Counts} {K L : Bits} {r T v : Time}
  {u : ℝ} {J A D : List Slot} {z : Slot} {Λ : Finset ℤ}
  {x : TrialField} {δ : unitInterval}

lemma readBox_meas (Λ : Finset ℤ) (r T : Time) (J : List Slot) :
    MeasurableSet {n | readBox Λ r T n = J} := by
  let : MeasurableSpace (List Slot) := ⊤
  have hm : Measurable (readBox Λ r T) :=
    measurable_pick (f:=fun _ => id) (a:=fun _ => []) (chronology_test Λ r T)
      (fun _ => measurable_const) measurable_const
  exact hm (t:={J}) trivial

lemma chronology.read_eq (h : chronology Λ r T n J) : readBox Λ r T n = J :=
  Graphical.pick_eq (p:=chronology Λ r T n) id [] ⟨h,fun _ g => g.unique h⟩

lemma readBox_spec (hn : good n) (Λ : Finset ℤ) (r T : Time) (J : List Slot) :
    chronology Λ r T n J ↔ readBox Λ r T n = J := by
  obtain ⟨L,h⟩ := chronology_exists hn Λ r T
  rw [h.read_eq]
  exact ⟨fun g => h.unique g,fun e => e ▸ h⟩

end TetrominoDeposition.Cell
