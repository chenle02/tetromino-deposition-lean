/-
Le Chen. T:sh-order, I13e–g. D3. A cheap inner gap extends the last group to the previous
hit. Book, Chapter 20. Adapts Sh.AnchorCrossings.Between.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Trace
public import TetrominoDeposition.Sh.UprightCrossings.Narrow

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

variable (f : p.Fine c C δ e H θ) (w : p.Trace c δ z u U X Y r n q m)
include w f

lemma Trace.join_left {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) {i : Fin k}
    (h : p.Along (z i) e r (before (q a).1) (after (q b).1)) :
    p.Along (z i) (e/4) r (before (q a).1) (after (q a).1) := by
  have ha := hab.trans hb
  have he := (splice_before_lt_after _).le.trans (Interior.cyl_after (w.hits.le hab hb))
  have ht := h _ (.inl rfl) le_rfl he
  have hs := w.near ha (.inl rfl) le_rfl (splice_before_lt_after _).le
  exact w.local_line f ha (f.label w.lines w.samples (w.hits.hit a ha).1 hs
    (le_trans ht f.relax))

lemma Trace.join_right {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) {i : Fin k}
    (h : p.Along (z i) e r (before (q a).1) (after (q b).1)) :
    p.Along (z i) (e/4) r (before (q b).1) (after (q b).1) := by
  have he := (Interior.cyl_before (w.hits.le hab hb)).trans (splice_before_lt_after _).le
  have ht := h _ (.inr (.inl rfl)) he le_rfl
  have hs := w.near hb (.inr (.inl rfl)) (splice_before_lt_after _).le le_rfl
  exact w.local_line f hb (f.label w.lines w.samples (w.hits.hit b hb).1 hs
    (le_trans ht f.relax))

lemma Trace.between {a b : ℕ} (hab : a < b) (hb : b ≤ n) {i : Fin k}
    (h : p.Along (z i) e r (before (q (a+1)).1) (after (q b).1))
    (hg : Charges.rest r p.v p.rate q m a ≤ p.cap H) :
    p.Along (z i) e r (after (q a).1) (before (q (a+1)).1) := by
  have ha : a+1 ≤ n := hab.trans_le hb
  have hm : m a ≤ m (a+1) := w.ordered f (Nat.le_succ a) ha
  let N := m (a+1)+1-m a
  have hn : m a+N = m (a+1)+1 := Nat.add_sub_of_le (Nat.le_succ_of_le hm)
  let x := after (q a).1
  let y := before (q (a+1)).1
  have hx := w.hits.hit a (Nat.le_of_succ_le ha)
  have hy := w.hits.hit (a+1) ha
  have hw : r.Within x y := ⟨hx.2.1.trans (splice_before_lt_after _).le,
    Lines.after_le_before (w.hits.lt _ _ (Nat.lt_succ_self a) ha),
    (splice_before_lt_after _).le.trans hy.2.2.1⟩
  have hx' : IsLayer none x := .inr (.inl rfl)
  have hy' : IsLayer none y := .inl rfl
  have hr := (w.samples.total w.added).old (cutting Y.1) w.valid hx' hy' hw
    (w.hits.unused ha)
  have h₁ := w.panels a (Nat.le_of_succ_le ha)
  have h₂ := w.panels (a+1) ha
  have hs : p.Span (m a) N (r.restrict x y) := by
    refine ⟨by unfold N; omega,by rw [hn]; exact h₂.bound,
      (Interior.cyl_before h₁.left.le).trans (splice_before_lt_after _).le,?_⟩
    rw [hn,face_succ]
    exact (Interior.cyl_before h₂.right.le).trans (splice_before_lt_after _).le
  have hp : p.Pinned (z i) e (r.restrict x y) := by
    right
    rw [(splice_restrict (cutting Y.1) w.valid hx' hy' hw).2.2]
    exact w.join_left f hab hb h _ hy' le_rfl (splice_before_lt_after _).le
  have ht : (N:ℝ)-2 ≤ (m (a+1):ℝ)-m a-1 := by
    have he := congrArg (fun i : ℕ => (i:ℝ)) hn
    push_cast at he
    linarith
  exact along_of_cut w.valid (f.narrow (w.lines.1 i) w.test hr.1 hs hp ht hg).2

lemma Trace.dear (a b : ℕ) (hab : a < b) (hb : b ≤ n)
    (h : p.One z e r q (a+1) b) (hn : ¬ p.One z e r q a b) :
    p.cap H ≤ Charges.rest r p.v p.rate q m a := by
  by_contra! hl
  obtain ⟨i,hi⟩ := h
  have hh := w.between f hab hb hi hl.le
  have ext : p.Along (z i) e r (after (q a).1) (after (q b).1) := by
    intro d hd h₁ h₂
    rcases le_total d (before (q (a+1)).1) with ht|ht
    · exact hh d hd h₁ ht
    · exact hi d hd ht h₂
  have ha := hab.le.trans hb
  have hs := w.near ha (.inr (.inl rfl)) (splice_before_lt_after _).le le_rfl
  have ht := ext _ (.inr (.inl rfl)) le_rfl (Interior.cyl_after (w.hits.le hab.le hb))
  have hm := f.label w.lines w.samples (w.hits.hit a ha).1 hs (le_trans ht f.relax)
  apply hn
  refine ⟨i,?_⟩
  intro d hd h₁ h₂
  rcases le_total d (after (q a).1) with h'|h'
  · exact le_trans (w.local_line f ha hm d hd h₁ h') (by linarith [f.he])
  · exact ext d hd h' h₂

end Panels

end TetrominoDeposition.Sh.Upright.Crossing
