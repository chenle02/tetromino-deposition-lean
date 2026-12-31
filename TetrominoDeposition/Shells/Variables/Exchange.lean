/-
Le Chen. Local action on a whole shell, including arrays off the clock support. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Variables.Restrictions
public import TetrominoDeposition.Cell.SwapClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (RecordZ AxisZ Copies Tag)
open Graphical (Time)

lemma assign_cons (B : ℝ → ℝ) (D : ℝ) (l : ℕ) (L : List ℕ) (z : Copies) :
    assign B D (l::L) z = assign B D L (Cell.exchangeAt (cylinder B D l) z) := rfl

lemma assign_append (B : ℝ → ℝ) (D : ℝ) (L R : List ℕ) (z : Copies) :
    assign B D (L ++ R) z = assign B D R (assign B D L z) := by
  simp [assign, Cell.assignment, List.foldl_append]

lemma undo (B : ℝ → ℝ) (D : ℝ) (L : List ℕ) (z : Copies) :
    assign B D L.reverse (assign B D L z) = z := by
  induction L generalizing z with
  | nil => rfl
  | cons l L ih =>
    rw [List.reverse_cons, assign_append, assign_cons B D l L, ih]
    exact Cell.exchange_twice _ _

@[simp] lemma side_true {A : Type} (x : A × A) : side true x = x.1 := rfl

@[simp] lemma side_false {A : Type} (x : A × A) : side false x = x.2 := rfl

def covers (B : ℝ → ℝ) (D : ℝ) (I : Band) (p : Tag) (l : ℕ) : Prop :=
  I.2 ≤ l ∧ |(p.1 : ℝ)| ≤ D * width B (radius l)

lemma splice_early (I : Band) {b : Cell.Horizon} (p : Tag) (h : b p ≤ (inner I).toNNReal)
    (x y : RecordZ) : crop I (Cell.splice b x y) p = crop I x p := by
  funext t
  simp only [crop, Cell.splice, min_eq_right h,
    min_eq_right (show b p ≤ (inner I).toNNReal + min t (span I).toNNReal from
      h.trans le_self_add)]
  ring

lemma splice_late (I : Band) {b : Cell.Horizon} (p : Tag) (h : (outer I).toNNReal ≤ b p)
    (x y : RecordZ) : crop I (Cell.splice b x y) p = crop I y p := by
  rw [outer_nn] at h
  funext t
  have ht := (add_le_add_right (min_le_right t (span I).toNNReal)
    (inner I).toNNReal).trans h
  simp only [crop, Cell.splice, min_eq_left ht, min_eq_left (le_self_add.trans h),
    sub_self, add_zero]

lemma crop_splice (B : ℝ → ℝ) (D : ℝ) (I : Band) (p : Tag) (l : ℕ)
    (x y : RecordZ) :
    crop I (Cell.splice (cylinder B D l) x y) p =
      if I.2 ≤ l ∧ |(p.1 : ℝ)| ≤ D * width B (radius l) then crop I y p else crop I x p := by
  split
  next h =>
    refine splice_late I p ?_ _ _
    simp only [cylinder, h.2, ite_true, outer_eq]
    exact Real.toNNReal_mono (radius_mono h.1)
  next h =>
    refine splice_early I p ?_ _ _
    unfold cylinder
    split
    next h' => exact Real.toNNReal_mono (radius_le_inner (lt_of_not_ge fun hl => h ⟨hl,h'⟩) _)
    next => exact zero_le

open scoped Classical in
lemma crop_exchange (B : ℝ → ℝ) (D : ℝ) (I : Band) (p : Tag) (l : ℕ)
    (z : Copies) (b : Bool) :
    side b (readBand I (Cell.exchangeAt (cylinder B D l) z)) p =
      side (if covers B D I p l then !b else b) (readBand I z) p := by
  have hh : ∀ X Y : AxisZ,
      side I.1 (Cell.refill (cylinder B D l) X Y) =
      Cell.splice (cylinder B D l) (side I.1 X) (side I.1 Y) := by
    intro X Y
    unfold side
    split <;> rfl
  by_cases h : I.2 ≤ l ∧ |(p.1 : ℝ)| ≤ D * width B (radius l) <;>
    cases b <;> simp only [readBand, Cell.exchangeAt, side_true, side_false, hh, crop_splice,
      covers, h, ite_false] <;> rfl

end TetrominoDeposition.Shells.Variables
