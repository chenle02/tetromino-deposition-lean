/-
Le Chen. One signed addition and the empty record. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Common.Change
public import TetrominoDeposition.Shells.Selected.Extra

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ Tag RecordZ)
open Graphical (Time)
open Insertion

def plant (u : ℝ) (d : Code) (X : AxisZ) : AxisZ :=
  update (source u) Finset.univ X (fun _ : Unit => d)

def blank : AxisZ := (fun _ _ => 0,fun _ _ => 0)

lemma blank_regular : RegularAxis blank := by
  let n : Graphical.Counts := fun _ _ => 0
  have hr : Graphical.regular n := Selected.patch_regular (fun _ => rfl)
    (fun _ _ _ _ => le_rfl) (fun _ _ => Eventually.of_forall fun _ => rfl)
    (fun _ _ h => (Nat.not_lt_zero _ h.2).elim)
    (fun _ _ _ h _ => (Nat.not_lt_zero _ h.2).elim)
  have hg : Selected.GoodHalf (fun _ _ => 0) := by
    refine ⟨n,fun _ => false,hr,?_⟩
    funext z s
    simp [Cell.storeField,Cell.fieldOf,Cell.stream,Cell.splitAt,Cell.splitCount,Cell.hits,n]
  exact hg.axis hg

lemma blank_quiet (t : ℝ) (z : Tag) : ¬ Launch blank t z := by
  intro h
  have hh := h.2
  simp [blank] at hh

def pointTerm (t : ℝ) (z w : Tag) (s : Time) : ℤ :=
  if z = w ∧ 0 < t ∧ t ≤ (s:ℝ) then 1 else 0

def pointHalf (t : ℝ) (z : Tag) (x : RecordZ) : RecordZ :=
  fun w s => x w s + pointTerm t z w s

def pointStep (t : ℝ) (z : Tag) (X : AxisZ) : AxisZ :=
  (pointHalf t z X.1,pointHalf (-t) z X.2)

lemma pointHalf_skip {t : ℝ} (ht : t ≤ 0) (z : Tag) (x : RecordZ) :
    pointHalf t z x = x := by
  funext w s
  simp [pointHalf,pointTerm,ht.not_gt]

lemma pointHalf_pos {t : ℝ} (ht : 0 < t) (z : Tag) (x : Cell.ClockField) :
    pointHalf t z (Cell.storeField x) = Cell.storeField (Cell.insertAt z t.toNNReal x) := by
  funext w s
  by_cases h : z = w ∧ t ≤ (s:ℝ) <;>
    simp [pointHalf,pointTerm,Cell.storeField,Cell.insertAt,ht,Real.toNNReal_le_iff_le_coe,h]

end TetrominoDeposition.Shells.Common
