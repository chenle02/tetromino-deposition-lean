/-
Le Chen. The opposite-colour gate reads only the prefix. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.Reader
public import TetrominoDeposition.Cell.MovedRoute
public import TetrominoDeposition.Cell.SiteMarks
public import TetrominoDeposition.Cell.RedrawTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Contacts

open Graphical Reader
open Cell (ClockField fieldOf field_sites elapsed elapsed_good resume_routes initialWindow)
open Cell.Competition (countsOf countsOf_field countsOf_meas)
open Cell.Redraw (prefixAt)

private lemma prefix_count {n : Counts} (hn : good n) (s : Time) :
    countsOf (prefixAt s (fieldOf n full)) = elapsed s n := by
  let X := fieldOf n full
  have hx := field_sites hn.1 full
  have eq : countsOf (prefixAt s X) = elapsed s (countsOf X) := by
    funext i r
    have ha : X (i,true) s ≤ X (i,true) (s+r) := (hx (i,true)).2.1 le_self_add
    have hb : X (i,false) s ≤ X (i,false) (s+r) := (hx (i,false)).2.1 le_self_add
    simp only [countsOf, prefixAt, Cell.restart, elapsed]
    omega
  exact eq.trans (congrArg (elapsed s) (countsOf_field hn.1 full))

/-- Reindexing the marks of the square leaves them constant. A launch
exactly at s is excluded on both sides of the comparison. -/
private lemma prefix_best {n : Counts} (hn : good n) {s t : Time} (hst : s ≤ t) (x y : ℤ) :
    best 1 (elapsed s n) full 0 (t-s) x y = best 1 n full s t x y := by
  have hroute (cs : List ℤ) (q : ℤ) :
      Route (elapsed s n) (Cell.marks full) 0 y (Ioc 0 (t-s)) cs x q ↔
        Route n (Cell.marks full) s y (Ioc s t) cs x q := by
    have e := (resume_routes hn s (Cell.marks full)).2 (initialWindow (t-s)) y cs x q
    simp only [initialWindow, add_zero, add_tsub_cancel_of_le hst] at e
    exact e
  have he : valuesAt 1 (elapsed s n) full 0 (t-s) x y = valuesAt 1 n full s t x y := by
    ext v
    exact exists_congr fun cs => and_congr (exists_congr (hroute cs)) Iff.rfl
  classical
  exact congrArg (fun V : Set ℝ => if V.Nonempty then (↑(sSup V) : WithBot ℝ) else ⊥) he

/-- A measurable test on the two restarted streams, valid at a fixed
cut for every good record, including the empty prefix s = t. -/
lemma opposite_reader (hp : PathMaxima) {s t : Time} (hst : s ≤ t) (A B : Sources) (a i : ℤ) :
    ∃ G : Set ClockField, MeasurableSet G ∧ ∀ n : Counts, good n →
      (prefixAt s (fieldOf n full) ∈ G ↔
        opposite (priced n t s A B a i) (priced n t s A B a (i+1))) := by
  let U := {z : Record | opposite (labels (t-s) A B a i z) (labels (t-s) A B a (i+1) z)}
  have hu : MeasurableSet U :=
    (labels_read (t-s) A B a i) (fun z p => opposite p (labels (t-s) A B a (i+1) z)) fun p =>
      (labels_read (t-s) A B a (i+1)) (fun _ q => opposite p q) fun q => test_const (opposite p q)
  let f := fun F : ClockField => (countsOf F, (0 : ℝ))
  have hf : Measurable f := countsOf_meas.prodMk measurable_const
  refine ⟨f ⁻¹' U, hu.preimage hf, ?_⟩
  intro n hn
  have he (D : Sources) (x : ℤ) : arrive (t-s) D x (elapsed s n,0) = arrivalScore n t s D x := by
    have h0 : (0 : Time) ≤ t-s := bot_le
    simp only [arrive,arrivalScore,Real.toNNReal_zero,
      read_best_eq hp (elapsed_good hn s) h0 (le_refl (t-s)),prefix_best hn hst]
  have hl (x : ℤ) : labels (t-s) A B a x (elapsed s n,0) = priced n t s A B a x := by
    simp only [labels,priced,he]
  simp only [mem_preimage,f,U,mem_ofPred_eq,prefix_count hn s,hl]

end TetrominoDeposition.Sh.Contacts
