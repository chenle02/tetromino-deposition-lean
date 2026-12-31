/-
Le Chen. A joint reader for the event at one price. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.ReaderPeak

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Contacts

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

end TetrominoDeposition.Sh.Contacts
