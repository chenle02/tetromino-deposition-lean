/-
Le Chen. T:sh-order, I13e–g. D3. Short outside gaps and their unconditional lower
estimates. Book, Chapter 20. Adapts Sh.AnchorCrossings.Outside.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Between

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Function
open scoped Classical
namespace TetrominoDeposition.Sh.Upright.Crossing
open Shells Shells.CuttingPlanarity
open Cell (AxisZ Tag)
open Shells.Lines (Clock Datum Adds Agree More Allowed)
namespace Panels

variable {p : Panels} {l : Datum} {c C δ : ℝ}

variable {e H : ℝ} {k : ℕ} {z : Fin k → Datum}
variable {θ : ℝ} {u : Fin k → ℕ → ℝ} {U : p.Idx → Points} {X Y : Clock}
variable {n : ℕ} {q : ℕ → ℝ × Tag} {m : ℕ → ℕ} {r : History}
open Diameter (splice_before_lt_after splice_restrict)

def headGap (r : History) (q : ℕ → ℝ × Tag) := r.restrict r.first (before (q 0).1)
def tailGap (r : History) (q : ℕ → ℝ × Tag) (n : ℕ) := r.restrict (after (q n).1) r.last
def leftPay (p : Panels) (r : History) (q : ℕ → ℝ × Tag) (m : ℕ → ℕ) :=
  cost p.v (headGap r q)+p.rate*m 0
def rightPay (p : Panels) (r : History) (q : ℕ → ℝ × Tag) (m : ℕ → ℕ) (n : ℕ) :=
  cost p.v (tailGap r q n)+p.rate*((p.K:ℝ)-m n-1)

variable (f : p.Fine c C δ e H θ) (w : p.Trace c δ z u U X Y r n q m)
include w

lemma Trace.left_gap :
    (headGap r q).Valid X.1 none ∧ p.Span 0 (m 0+1) (headGap r q) ∧
    (headGap r q).finish = r.site (before (q 0).1) := by
  have h := w.hits.hit 0 (Nat.zero_le _)
  have hp := w.panels 0 (Nat.zero_le _)
  have hw : r.Within r.first (before (q 0).1) :=
    ⟨le_rfl,h.2.1,(splice_before_lt_after _).le.trans h.2.2.1⟩
  have hc := cutting Y.1
  refine ⟨((w.samples.total w.added).old hc w.valid w.valid.1 (.inl rfl) hw
    w.hits.unused_first).1,⟨by omega,by rw [Nat.zero_add]; exact hp.bound,?_,?_⟩,
    (splice_restrict hc w.valid w.valid.1 (.inl rfl) hw).2.2⟩
  · change before (p.face 0) ≤ r.first
    simpa [face] using w.strip.1
  · rw [Nat.zero_add,face_succ]
    exact (Interior.cyl_before hp.right.le).trans (splice_before_lt_after _).le

include f in
lemma Trace.right_gap :
    (tailGap r q n).Valid X.1 none ∧ p.Span (m n) (p.K-m n) (tailGap r q n) := by
  have h := w.hits.hit n le_rfl
  have hp := w.panels n le_rfl
  have hw : r.Within (after (q n).1) r.last :=
    ⟨h.2.1.trans (splice_before_lt_after _).le,h.2.2.1,le_rfl⟩
  have ht := hp.bound
  refine ⟨((w.samples.total w.added).old (cutting Y.1) w.valid (.inr (.inl rfl))
    w.valid.2.1 hw w.hits.unused_last).1,by omega,by omega,
    (Interior.cyl_before hp.left.le).trans (splice_before_lt_after _).le,?_⟩
  rw [Nat.add_sub_of_le ht.le,face_end f.hK]
  exact w.strip.2

include f in
lemma Trace.outside :
    -p.toll ≤ p.leftPay r q m ∧ -p.toll ≤ p.rightPay r q m n := by
  obtain ⟨hl,hs,he⟩ := w.left_gap
  obtain ⟨hr,ht⟩ := w.right_gap f
  obtain ⟨i,hi⟩ := w.single f 0 (Nat.zero_le n)
  obtain ⟨j,hj⟩ := w.single f n le_rfl
  have ha : p.Pinned (z i) e (headGap r q) := by
    right
    rw [he]
    exact w.join_left f le_rfl (Nat.zero_le n) hi _ (.inl rfl) le_rfl
      (splice_before_lt_after _).le
  have hb : p.Pinned (z j) e (tailGap r q n) := .inl
    (w.join_right f le_rfl le_rfl hj _ (.inr (.inl rfl)) (splice_before_lt_after _).le le_rfl)
  refine ⟨f.outside_low w.test hl hs (f.pin (w.lines.1 i) hl hs ha) ?_,
    f.outside_low w.test hr ht (f.pin (w.lines.1 j) hr ht hb) ?_⟩
  · push_cast; linarith
  · rw [Nat.cast_sub (w.panels n le_rfl).bound.le]

include f in
lemma Trace.ends {i : Fin k} (h : p.Along (z i) e r (before (q 0).1) (after (q n).1))
    (h₁ : p.leftPay r q m ≤ p.cap H) (h₂ : p.rightPay r q m n ≤ p.cap H) :
    (m 0:ℝ)+1 ≤ θ*p.K ∧ (p.K:ℝ)-m n ≤ θ*p.K ∧ p.tube (z i) e r := by
  obtain ⟨hl,hs,he⟩ := w.left_gap
  obtain ⟨hr,ht⟩ := w.right_gap f
  have ha : p.Pinned (z i) e (headGap r q) := by
    right
    rw [he]
    exact w.join_left f (Nat.zero_le n) le_rfl h _ (.inl rfl) le_rfl
      (splice_before_lt_after _).le
  have hb : p.Pinned (z i) e (tailGap r q n) := .inl
    (w.join_right f (Nat.zero_le n) le_rfl h _ (.inr (.inl rfl)) (splice_before_lt_after _).le le_rfl)
  obtain ⟨nl,tl⟩ := f.narrow (t := m 0) (w.lines.1 i) w.test hl hs ha (by push_cast; linarith) h₁
  obtain ⟨nr,tr⟩ := f.narrow (t := (p.K:ℝ)-m n-1) (w.lines.1 i) w.test hr ht hb
    (by rw [Nat.cast_sub (w.panels n le_rfl).bound.le]; linarith) h₂
  push_cast at nl
  rw [Nat.cast_sub (w.panels n le_rfl).bound.le] at nr
  refine ⟨nl,nr,?_⟩
  intro d hd
  rcases le_total d (before (q 0).1) with h'|h'
  · exact along_of_cut w.valid tl d hd.1 hd.2.1 h'
  rcases le_total d (after (q n).1) with h''|h''
  · exact h d hd.1 h' h''
  · exact along_of_cut w.valid tr d hd.1 h'' hd.2.2

end Panels

end TetrominoDeposition.Sh.Upright.Crossing
