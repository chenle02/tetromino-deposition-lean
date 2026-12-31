/-
Le Chen. I5. Book, Chapter 20. Adapted from SQ1 Q7, Sh/Contacts/ Reader, ReaderPrefix.
-/
module

public import TetrominoDeposition.Sh.UprightContacts.Core.ReaderPeak
public import TetrominoDeposition.Cell.MovedRoute
public import TetrominoDeposition.Cell.SiteMarks
public import TetrominoDeposition.Cell.RedrawTarget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

section
open MeasureTheory Set

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

open Graphical

namespace Reader

abbrev Record := Counts × ℝ

def arrive (t : Time) (A : Sources) (x : ℤ) (z : Record) : WithBot ℝ :=
  A.toFinset.sup fun p =>
    decode (code (reaches z.1 t z.2.toNNReal t x p.1)) + (p.2 : WithBot ℝ)

def labels (t : Time) (A B : Sources) (a x : ℤ) (z : Record) : WithBot ℝ × WithBot ℝ :=
  (arrive t A x z, arrive t B x z + ((a : ℝ) : WithBot ℝ))

def value (t : Time) (A B : Sources) (a x : ℤ) (z : Record) : WithBot ℝ :=
  let p := labels t A B a x z
  max p.1 p.2 + decode (code fun k => ∃ i, reaches z.1 t 0 z.2.toNNReal i x k)

lemma cut_meas : Measurable (fun z : Record => z.2.toNNReal) := by fun_prop

lemma arrive_read (t : Time) (A : Sources) (x : ℤ) : Readable (arrive t A x) := by
  classical
  unfold arrive
  induction A.toFinset using Finset.induction_on with
  | empty => simp only [Finset.sup_empty]; exact Readable.const _
  | @insert p J _ ih =>
    simp only [Finset.sup_insert]
    have hp : Readable (fun z : Record =>
        decode (code (reaches z.1 t z.2.toNNReal t x p.1))) :=
      read_peak (reaches_meas measurable_fst cut_meas measurable_const t x p.1)
    exact hp.map₂ ih (fun u v => (u + (p.2 : WithBot ℝ)) ⊔ v)

lemma labels_read (t : Time) (A B : Sources) (a x : ℤ) : Readable (labels t A B a x) :=
  (arrive_read t A x).map₂ (arrive_read t B x) (fun u v => (u, v + ((a : ℝ) : WithBot ℝ)))

lemma value_read (t : Time) (A B : Sources) (a x : ℤ) : Readable (value t A B a x) := by
  have hr : Readable (fun z : Record =>
      decode (code fun k => ∃ i, reaches z.1 t 0 z.2.toNNReal i x k)) :=
    read_peak fun k => test_exists fun i =>
      reaches_meas measurable_fst measurable_const cut_meas t i x k
  exact (labels_read t A B a x).map₂ hr (fun p v => max p.1 p.2 + v)

def event (t : Time) (A B : Sources) (a : ℤ) (h : ℝ) : Set Record :=
  {z | ∃ i : ℤ, opposite (labels t A B a i z) (labels t A B a (i+1) z) ∧
    ∀ k : ℤ, value t A B a k z ≤ value t A B a i z + (h : WithBot ℝ) ∧
      value t A B a k z ≤ value t A B a (i+1) z + (h : WithBot ℝ)}

lemma event_meas (t : Time) (A B : Sources) (a : ℤ) (h : ℝ) :
    MeasurableSet (event t A B a h) := by
  have pair (i j : ℤ) : MeasurableSet {z | opposite (labels t A B a i z)
      (labels t A B a j z)} :=
    (labels_read t A B a i) (fun z p => opposite p (labels t A B a j z)) fun p =>
      (labels_read t A B a j) (fun _ q => opposite p q) fun _ => test_const _
  have near (k i : ℤ) : MeasurableSet {z | value t A B a k z ≤
      value t A B a i z + (h : WithBot ℝ)} :=
    (value_read t A B a k) (fun z u => u ≤ value t A B a i z + (h : WithBot ℝ)) fun u =>
      (value_read t A B a i) (fun _ v => u ≤ v + (h : WithBot ℝ)) fun _ => test_const _
  exact test_exists fun i => (pair i (i+1)).inter
    (test_forall fun k => (near k i).inter (near k (i+1)))

end Reader

open Reader

/-- Every price has one measurable reader on all records, correct at
each valid cut of a good record. The two physical windows are (r,t] and (0,r]. -/
lemma contact_reader (hp : PathMaxima) (hs : ScoreMaxima) (t : Time) (A B : Sources) (a : ℤ)
    (h : ℝ) :
    ∃ E : Set (Counts × ℝ), MeasurableSet E ∧ ∀ n : Counts, good n →
      ∀ r : ℝ, r ∈ Ioc 0 (t : ℝ) → ((n,r) ∈ E ↔ Contact n t r.toNNReal A B a h) := by
  refine ⟨event t A B a h, event_meas t A B a h, ?_⟩
  intro n hn r hr
  have hrt := Real.toNNReal_le_iff_le_coe.mpr hr.2
  have he (D : Sources) (x : ℤ) : arrive t D x (n,r) = arrivalScore n t r.toNNReal D x := by
    simp only [arrive,arrivalScore,read_best_eq hp hn hrt (le_refl t)]
  have hl (x : ℤ) : labels t A B a x (n,r) = priced n t r.toNNReal A B a x := by
    simp only [labels,priced,he]
  have hv (x : ℤ) : value t A B a x (n,r) = total n t r.toNNReal A B a x := by
    simp only [value,hl,read_free_eq hp hs hn hrt,total,continuation]
  simp only [event,mem_ofPred_eq,hl,hv,Contact]

end TetrominoDeposition.Sh.Upright.IntegerContacts

end

section
open MeasureTheory Set

namespace TetrominoDeposition.Sh.Upright.IntegerContacts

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

/-- Reindexing the marks of the bar leaves them constant. A launch
exactly at s is excluded on both sides of the comparison. -/
private lemma prefix_best {n : Counts} (hn : good n) {s t : Time} (hst : s ≤ t) (x y : ℤ) :
    best (3/4) (elapsed s n) full 0 (t-s) x y = best (3/4) n full s t x y := by
  have hroute (cs : List ℤ) (q : ℤ) :
      Route (elapsed s n) (Cell.marks full) 0 y (Ioc 0 (t-s)) cs x q ↔
        Route n (Cell.marks full) s y (Ioc s t) cs x q := by
    have e := (resume_routes hn s (Cell.marks full)).2 (initialWindow (t-s)) y cs x q
    simp only [initialWindow, add_zero, add_tsub_cancel_of_le hst] at e
    exact e
  have he : valuesAt (3/4) (elapsed s n) full 0 (t-s) x y = valuesAt (3/4) n full s t x y := by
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

end TetrominoDeposition.Sh.Upright.IntegerContacts

end
