/-
Le Chen. T:sh-order, unit 4. Transport a legal parent's path from the one-cell rule to the
upright bar. The offset list is unchanged.
-/
module

public import TetrominoDeposition.Bar.ParentTarget
public import TetrominoDeposition.Cell.ParentClosure
public import TetrominoDeposition.Cell.SelectedStep

@[expose] public section
noncomputable section

set_option autoImplicit false

open Function Set

namespace TetrominoDeposition.Bar

open Graphical Cell

namespace Parent

/-- Check the two contact rules directly in the finite catalogue. -/
lemma same_output (e : Bool) : footprint ((1,e) : Mark) = footprint (cell e) := by
  cases e <;> decide

lemma same_readers (e : Bool) : readers ((1,e) : Mark) = readers (cell e) := by
  cases e <;> decide

lemma weight_shift (e : Bool) :
    ∀ c ∈ readers (cell e), weight ((1,e) : Mark) 0 c = 3 + weight (cell e) 0 c := by
  cases e <;> decide

variable {n : Counts} {b : Bits} {C : Parents} {s u : Time}
  {w : Set Time} {x y q : ℤ} {l : List ℤ}

lemma covers : cover n (barMarks b) y u ↔ cover n (marks b) y u := by
  constructor <;> rintro ⟨i, g, ⟨hr, rfl⟩, hj⟩ <;> refine ⟨i, _, ⟨hr, rfl⟩, ?_⟩ <;>
    simpa only [barMarks, marks, same_output] using hj

/-- Each recorded launch earns three extra cells, including every stay. -/
lemma lift_route (hr : Route n (marks b) s y w l x q) :
    Route n (barMarks b) s y w l x (3 * (l.length : ℤ) + q) := by
  induction hr with
  | stop no =>
    simp only [List.length_nil, Nat.cast_zero, mul_zero, add_zero]
    exact .stop fun _ hu hg => no _ hu (covers.mp hg)
  | @step y w u i g c cs x z hu hf hj hl hc _ ih =>
    let e := b (i, leftLim (n i) u)
    have hg : cell e = g := hf.2
    subst g
    have he : y-i = 0 := by simpa only [(cell_data e).1, Finset.mem_singleton] using hj
    have fire : fires n (barMarks b) i u (1,e) := ⟨hf.1, rfl⟩
    have hnew := Route.step hu fire (by rw [same_output]; exact hj)
      (fun _ hv h => hl _ hv (covers.mp h)) (by rw [same_readers]; exact hc) ih
    rw [he, weight_shift e c hc] at hnew
    rw [he, List.length_cons, Nat.cast_add, Nat.cast_one]
    convert hnew using 1
    omega

lemma selected_path (hn : good n) (hc : Legal b C) (hw : BddAbove w)
    (hs : ∀ v ∈ w, s < v ∧ Ioo s v ⊆ w) (y : ℤ) :
    barSelected n C w y ∈ paths n (barMarks b) s y w :=
  lift_route (selected_route hn hc hw hs y)

/-- Increasing the reward of every letter commutes with adding the latest
launch to the selected path. -/
lemma selected_extend (hn : good n) (hc : Legal b C) (hw : BddAbove w)
    (hs : ∀ v ∈ w, s < v ∧ Ioo s v ⊆ w) (hu : u ∈ w) (hr : ring n y u)
    (hl : ∀ v ∈ w, cover n (barMarks b) y v → v ≤ u) :
    let p := (y, leftLim (n y) u)
    barSelected n C w y =
      extend (barMarks b p) 0 (C p) (barSelected n C (Ioo s u) (y+C p)) := by
  intro p
  let lift (q : List ℤ × ℤ × ℤ) := (q.1, q.2.1, 3 * (q.1.length : ℤ) + q.2.2)
  change lift (selected n C w y) = extend (barMarks b p) 0 (C p)
    (lift (selected n C (Ioo s u) (y+C p)))
  have h := selected_step hn hc hw hs hu hr
    (fun _ hv h => hl _ hv (covers.mpr (cover_iff.mpr h)))
  change selected n C w y =
    extend (cell (b p)) 0 (C p) (selected n C (Ioo s u) (y+C p)) at h
  rw [h]
  simp only [lift, Graphical.extend, barMarks, weight_shift _ _ (hc p),
    List.length_cons, Nat.cast_add, Nat.cast_one, Prod.mk.injEq, true_and]
  omega

end Parent

theorem barParentPaths : BarParentPaths := by
  intro n hn b C hc P w hw
  refine ⟨fun _ hs y => Parent.selected_path hn hc hw hs y, ?_⟩
  intro a d he hsep y p l e
  obtain ⟨hlist, hsite, -⟩ := (parentPaths n hn b C hc w hw).2.2.2.2 a d he hsep y
  refine ⟨hlist, hsite, ?_⟩
  change 3 * ((selected n C w y).1.length : ℤ) +
    ((selected n C w y).1.count 0 : ℤ) = _
  rw [hlist, List.length_append, List.count_append, Nat.cast_add, Nat.cast_add]
  dsimp only [e, l, P, barSelected]
  omega

end TetrominoDeposition.Bar
