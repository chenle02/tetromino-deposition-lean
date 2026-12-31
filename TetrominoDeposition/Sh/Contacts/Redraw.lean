/-
Le Chen. T:sh-order. Prefix agreement and contraction of the continuation error.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.Prefix

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical

variable {n m : Counts} {r s t : Time} {d : ℝ}

/-- Agreement on the untouched physical interval. A launch at r may change. -/
def SamePrefix (n m : Counts) (r t : Time) : Prop :=
  ∀ u ∈ Ioc r t, ∀ i, ring n i u ↔ ring m i u

lemma SamePrefix.symm (e : SamePrefix n m r t) : SamePrefix m n r t :=
  fun u hu i => (e u hu i).symm

lemma SamePrefix.sub (e : SamePrefix n m r t) {v : Time} (hrs : r ≤ s) (hvt : v ≤ t) :
    SamePrefix n m s v :=
  fun u hu => e u ⟨hrs.trans_lt hu.1, hu.2.trans hvt⟩

/-- The same launches give the same words. The use of constant marks
is essential because the indices on the two streams need not agree. -/
lemma SamePrefix.route (e : SamePrefix n m r t) {i j q : ℤ} {cs : List ℤ}
    {w : Set Time} (hw : w ⊆ Ioc r t)
    (h : Route n (Cell.marks full) r i w cs j q) :
    Route m (Cell.marks full) r i w cs j q := by
  have hf (u : Time) (hu : u ∈ Ioc r t) (x : ℤ) (g : Mark) :
      fires n (Cell.marks full) x u g ↔ fires m (Cell.marks full) x u g :=
    and_congr (e u hu x) Iff.rfl
  have hc (u : Time) (hu : u ∈ Ioc r t) (x : ℤ) :
      cover n (Cell.marks full) x u ↔ cover m (Cell.marks full) x u :=
    exists_congr fun a => exists_congr fun g => and_congr (hf u hu a g) Iff.rfl
  induction h with
  | stop none => exact .stop fun u hu hv => none u hu ((hc u (hw hu) _).mpr hv)
  | step hu fire hit last read _ ih =>
    exact .step hu ((hf _ (hw hu) _ _).mp fire) hit
      (fun v hv hv' => last v hv ((hc v (hw hv) _).mpr hv')) read
      (ih fun _ hv => ⟨hv.1, hv.2.le.trans (hw hu).2⟩)

lemma SamePrefix.best_eq (e : SamePrefix n m r t) (i j : ℤ) :
    best 1 n full r t i j = best 1 m full r t i j := by
  have he : valuesAt 1 n full r t i j = valuesAt 1 m full r t i j := by
    ext v
    exact exists_congr fun _ => and_congr (exists_congr fun _ =>
      ⟨e.route Subset.rfl, e.symm.route Subset.rfl⟩) Iff.rfl
  unfold best
  rw [he]

lemma SamePrefix.arrival_eq (e : SamePrefix n m r t) (A : Sources) (i : ℤ) :
    arrivalScore n t r A i = arrivalScore m t r A i := by
  simp only [arrivalScore, e.best_eq]

lemma SamePrefix.priced_eq (e : SamePrefix n m r t) (A B : Sources) (a : ℤ) :
    priced n t r A B a = priced m t r A B a := by
  funext i
  simp only [priced, e.arrival_eq]

/-- Every bound on the free-score difference at r propagates to all
sites at every larger physical cut s. No maximizer is selected measurably. -/
lemma SamePrefix.continuation_le (e : SamePrefix n m r t)
    (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n) (hm : good m)
    (hd : ∀ i, continuation n r i ≤ continuation m r i + d)
    (hrs : r ≤ s) (hst : s ≤ t) (i : ℤ) :
    continuation n s i ≤ continuation m s i + d := by
  obtain ⟨j, hj⟩ := (continuation_cut hp hs hn hrs i).1
  dsimp only at hj
  have up := (continuation_cut hp hs hm hrs i).2 (mem_range_self j)
  apply WithBot.coe_le_coe.mp
  rw [← hj, (e.sub le_rfl hst).best_eq, WithBot.coe_add]
  refine le_trans ?_ (add_le_add_left up _)
  rw [add_assoc, ← WithBot.coe_add]
  exact add_le_add_right (WithBot.coe_le_coe.mpr (hd j)) _

lemma SamePrefix.continuation_abs (e : SamePrefix n m r t)
    (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n) (hm : good m)
    (hd : ∀ i, |continuation m r i - continuation n r i| ≤ d)
    (hrs : r ≤ s) (hst : s ≤ t) (i : ℤ) :
    |continuation m s i - continuation n s i| ≤ d := by
  have f := e.continuation_le hp hs hn hm
    (d := d) (fun j => by linarith only [(abs_le.mp (hd j)).1]) hrs hst i
  have g := e.symm.continuation_le hp hs hm hn
    (d := d) (fun j => by linarith only [(abs_le.mp (hd j)).2]) hrs hst i
  exact abs_le.mpr ⟨by linarith only [f], by linarith only [g]⟩

end TetrominoDeposition.Sh.Contacts
