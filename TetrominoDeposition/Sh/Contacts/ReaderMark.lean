/-
Le Chen. A joint reader for the times retained after a replacement. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.Reader
public import TetrominoDeposition.Sh.Contacts.MarkCost

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Contacts

open Graphical

namespace Reader

private lemma opposite_lists {n : Counts} {t s : Time} {A B : Sources} {a x y : ℤ}
    (h : opposite (priced n t s A B a x) (priced n t s A B a y)) :
    A ≠ [] ∧ B ≠ [] := by
  constructor
  · rintro rfl
    simp [opposite,priced,arrivalScore] at h
  · rintro rfl
    simp [opposite,priced,arrivalScore] at h

/-- For two opposite labels, the two qualifying tests are equivalent
to pointwise comparisons with every site at the same cut. -/
private lemma relative_iff (hp : PathMaxima) (hs : ScoreMaxima) {n : Counts} (hn : good n)
    {s t : Time} (hst : s ≤ t) (A B : Sources) (a : ℤ) (d : ℝ) :
    let p := priced n t s A B a
    let V := total n t s A B a
    (∃ x y : ℤ, opposite (p x) (p y) ∧
      ∀ k : ℤ, V k ≤ V x + (d : WithBot ℝ) ∧ V k ≤ V y + (d : WithBot ℝ)) ↔
      Both n t s A B a (jointBest n t A B a - d) := by
  intro p V
  have bound (z : ℤ) :
      ((jointBest n t A B a - d : ℝ) : WithBot ℝ) ≤ V z ↔
        (jointBest n t A B a : WithBot ℝ) ≤ V z + (d : WithBot ℝ) := by
    rw [← WithBot.add_le_add_iff_right (WithBot.coe_ne_bot (a := d)),
      ← WithBot.coe_add, sub_add_cancel]
  constructor
  · rintro ⟨x,y,hcol,h⟩
    obtain ⟨ha,hb⟩ := opposite_lists hcol
    obtain ⟨k,hk⟩ := (jointBest_cut hp hs hn hst ha hb a).1
    have eq : V k = (jointBest n t A B a : WithBot ℝ) := hk
    exact ⟨x,y,hcol,(bound x).mpr (eq.ge.trans (h k).1),
      (bound y).mpr (eq.ge.trans (h k).2)⟩
  · rintro ⟨x,y,hcol,hx,hy⟩
    obtain ⟨ha,hb⟩ := opposite_lists hcol
    refine ⟨x,y,hcol,fun k => ?_⟩
    have hu := (jointBest_cut hp hs hn hst ha hb a).2 (mem_range_self k)
    exact ⟨hu.trans ((bound x).mp hx),hu.trans ((bound y).mp hy)⟩

/-- Both labels qualify. Here the two sites need not be adjacent. -/
def pairEvent (t : Time) (A B : Sources) (a : ℤ) (d : ℝ) : Set Record :=
  {z | z.2 ∈ Ioc (0 : ℝ) (t : ℝ) ∧
    ∃ x y : ℤ, opposite (labels t A B a x z) (labels t A B a y z) ∧
      ∀ k : ℤ, value t A B a k z ≤ value t A B a x z + (d : WithBot ℝ) ∧
        value t A B a k z ≤ value t A B a y z + (d : WithBot ℝ)}

lemma pairEvent_meas (t : Time) (A B : Sources) (a : ℤ) (d : ℝ) :
    MeasurableSet (pairEvent t A B a d) := by
  have cut : MeasurableSet {z : Record | z.2 ∈ Ioc (0 : ℝ) (t : ℝ)} :=
    measurable_snd measurableSet_Ioc
  have pair (i j : ℤ) : MeasurableSet {z | opposite (labels t A B a i z)
      (labels t A B a j z)} :=
    (labels_read t A B a i) (fun z p => opposite p (labels t A B a j z)) fun p =>
      (labels_read t A B a j) (fun _ q => opposite p q) fun q => test_const (opposite p q)
  have near (k i : ℤ) : MeasurableSet {z | value t A B a k z ≤
      value t A B a i z + (d : WithBot ℝ)} :=
    (value_read t A B a k) (fun z u => u ≤ value t A B a i z + (d : WithBot ℝ)) fun u =>
      (value_read t A B a i) (fun _ v => u ≤ v + (d : WithBot ℝ)) fun v => test_const (u ≤ v + (d : WithBot ℝ))
  exact cut.inter (test_exists fun i => test_exists fun j => (pair i j).inter
    (test_forall fun k => (near k i).inter (near k j)))

lemma pairEvent_eq (hp : PathMaxima) (hs : ScoreMaxima) {n : Counts} (hn : good n)
    (t : Time) (A B : Sources) (a : ℤ) (d : ℝ) :
    {r | (n,r) ∈ pairEvent t A B a d} = qualify n t A B a (jointBest n t A B a - d) := by
  ext r
  by_cases hr : r ∈ Ioc 0 (t : ℝ)
  · have hrt := Real.toNNReal_le_iff_le_coe.mpr hr.2
    have he (D : Sources) (x : ℤ) : arrive t D x (n,r) = arrivalScore n t r.toNNReal D x := by
      simp only [arrive,arrivalScore,read_best_eq hp hn hrt (le_refl t)]
    have hl (x : ℤ) : labels t A B a x (n,r) = priced n t r.toNNReal A B a x := by
      simp only [labels,priced,he]
    have hv (x : ℤ) : value t A B a x (n,r) = total n t r.toNNReal A B a x := by
      simp only [value,hl,read_free_eq hp hs hn hrt,total,continuation]
    simp only [pairEvent,qualify,mem_ofPred_eq,hr,true_and,hl,hv]
    exact relative_iff hp hs hn hrt A B a d
  · simp only [pairEvent,qualify,mem_ofPred_eq,hr,false_and]

end Reader

open Reader Cell.LastAge

/-- The inner volume condition uses the entire qualifying section of
the same record. The equality holds at every real observation time. -/
lemma markedCuts_reader (hp : PathMaxima) (hs : ScoreMaxima) (t : Time)
    (A B : Sources) (a i : ℤ) (R : ℝ) :
    ∃ E : Set (Counts × ℝ), MeasurableSet E ∧ ∀ n : Counts, good n →
      ∀ r : ℝ, (n,r) ∈ E ↔ r ∈ markedCuts n t A B a i R := by
  refine ⟨_,marked_meas (pairEvent_meas t A B a i) R,?_⟩
  intro n hn r
  change r ∈ marked {u | (n,u) ∈ pairEvent t A B a i} R ↔ _
  rw [markedCuts,pairEvent_eq hp hs hn]

end TetrominoDeposition.Sh.Contacts
