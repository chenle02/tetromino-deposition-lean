/-
Le Chen. Marked descendants on the line. Book, Chapters 13 and 14.
-/
module

public import TetrominoDeposition.Cell.VerticalChoice
public import TetrominoDeposition.Cell.PriorityTurn

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped ENNReal

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure S} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {B R : Ω → Bits} {α β : unitInterval} {r t : Time}
  {p : ParentHistory} {y : ℤ}

lemma ancestor_mono (hp : good p.1.1) (u : ℝ) (r t : Time) :
    Monotone (ancestor u r t p) :=
  (parentPaths p.1.1 hp p.1.2 _ (parents_legal p.1.1 p.1.2 0 t (initialLine u) true p.2)
    (Ioc r t) ⟨t,fun _ h => h.2⟩).2.2.1

lemma descendant_interval (hp : good p.1.1) (u : ℝ) (r t : Time) :
    OrdConnected (descendants u r t p) :=
  (ordConnected_singleton (a:=(0:ℤ))).preimage_mono (ancestor_mono hp u r t)

lemma moved_ancestor (hp : good p.1.1) (u : ℝ) (r t : Time) (y d : ℤ)
    (hd : good (shift d p.1.1)) :
    ancestor u r t (moveHistory d p) y = ancestor u r t p (y+d) - d := by
  have eq := (parentSymmetries p.1.1 hp p.1.2 0 t (initialLine u) true p.2 (Ioc r t)
    ⟨t,fun _ hu => hu.2⟩ (y+d)).1 d
  have he : shift d (initialLine u) = fun i => initialLine u i + u*d := by
    funext i
    simp [shift,initialLine,mul_add]
  unfold chosenWord at eq
  rw [add_sub_cancel_right,he,parents_vertical hd] at eq
  change y + (chosenWord (shift d p.1.1) (p.1.2 ∘ bitShift d) 0 t
    (initialLine u) true (p.2 ∘ bitShift d) (Ioc r t) y).sum =
    y+d + (chosenWord p.1.1 p.1.2 0 t (initialLine u) true p.2 (Ioc r t) (y+d)).sum - d
  unfold chosenWord
  rw [eq]
  omega

lemma read_moved (h : MarkedClocks α P N B) (R : Ω → Bits) (u : ℝ) (r t : Time) :
    ∀ᵐ ω ∂P, ∀ d y : ℤ,
      readAncestor u r t (moveHistory d (parentRecord N B R ω)) y =
      ancestor u r t (parentRecord N B R ω) (y+d) - d := by
  apply ae_all_iff.mpr
  intro d
  filter_upwards [(depth_and_good h.1).2,(depth_and_good (shifted_inputs h d).1).2]
    with ω hn hd
  intro y
  rw [readAncestor_eq (p:=moveHistory d (parentRecord N B R ω)) hd]
  exact moved_ancestor hn u r t y d hd

end TetrominoDeposition.Cell
