/-
Le Chen. T:sh-order, I13e–g. D3. A consecutive group in the final, narrow tube. Book,
Chapter 20. Adapts Sh.AnchorCrossings.Trace.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Group
public import TetrominoDeposition.Sh.UprightCrossings.Pieces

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

structure Trace (p : Panels) (c δ : ℝ) (z : Fin k → Datum) (u : Fin k → ℕ → ℝ)
    (U : p.Idx → Points) (X Y : Clock) (r : History) (n : ℕ)
    (q : ℕ → ℝ × Tag) (m : ℕ → ℕ) : Prop where
  lines : Allowed p.D δ p.d z
  samples : p.Samples U
  test : p.input c X.1
  added : Adds (p.bundle z u U) X Y
  run : p.Run z u δ U X
  valid : r.Valid Y.1 none
  strip : p.inStrip r
  hits : Lines.Listed (p.bundle z u U) r n q
  panels : ∀ i ≤ n, p.InPanel (m i) (q i)

def Along (p : Panels) (l : Datum) (e : ℝ) (r : History) (a b : Layer) : Prop :=
  ∀ d, IsLayer none d → a ≤ d → d ≤ b → p.Close l e (time d) (r.site d)

def One (p : Panels) (z : Fin k → Datum) (e : ℝ) (r : History)
    (q : ℕ → ℝ × Tag) (a b : ℕ) : Prop :=
  ∃ i, p.Along (z i) e r (before (q a).1) (after (q b).1)

lemma Along.cut {a b : Layer} (hr : r.Valid X.1 none)
    (h : p.Along l e r a b) : p.tube l e (r.restrict a b) := by
  intro d hd
  rw [site_piece hr.2.2.2.1 (show d ∈ Icc a b from hd.2)]
  exact h d hd.1 hd.2.1 hd.2.2

lemma along_of_cut {a b : Layer} (hr : r.Valid X.1 none)
    (h : p.tube l e (r.restrict a b)) : p.Along l e r a b := by
  intro d hd ha hb
  have ht := h d ⟨hd,ha,hb⟩
  rw [site_piece hr.2.2.2.1 (show d ∈ Icc a b from ⟨ha,hb⟩)] at ht
  exact ht

variable (f : p.Fine c C δ e H θ) (w : p.Trace c δ z u U X Y r n q m)

include w in
lemma Trace.near {i : ℕ} (hi : i ≤ n) {d : Layer} (hd : IsLayer none d)
    (ha : before (q i).1 ≤ d) (hb : d ≤ after (q i).1) :
    |(r.site d:ℝ)-(q i).2.1| ≤ 1 :=
  (w.hits.hit _ hi).site_near (cutting Y.1) w.valid hd ha hb

include w f in
lemma Trace.local_line {a : ℕ} (ha : a ≤ n) {i : Fin k}
    (h : q a ∈ p.changes (z i) (u i) U) :
    p.Along (z i) (e/4) r (before (q a).1) (after (q a).1) := by
  intro d hd h₁ h₂
  have ht : time d = (q a).1 := le_antisymm (Interior.time_mono h₂) (Interior.time_mono h₁)
  rw [ht]
  exact (f.close_hit (w.lines.1 i) w.samples h (w.near ha hd h₁ h₂)).2.2

include w f in
lemma Trace.single (a : ℕ) (ha : a ≤ n) : p.One z e r q a a := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp (w.hits.hit a ha).1
  exact ⟨i,fun d hd h₁ h₂ => le_trans (w.local_line f ha hi d hd h₁ h₂) (by linarith [f.he])⟩

include w f in
lemma Trace.ordered {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) : m a ≤ m b :=
  w.hits.panel_le (K := p.K) (a := p.a) f.hs
    (fun i hi => ⟨(w.panels i hi).bound,(w.panels i hi).left.le,(w.panels i hi).right⟩) hab hb

include w f in
lemma Trace.group_price {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) {i : Fin k}
    (h : p.Along (z i) e r (before (q a).1) (after (q b).1)) :
    (z i).2.2*p.S.B p.r/p.K*((m b:ℝ)-m a+1)-p.loss ≤ Charges.part r p.v p.rate q m a b := by
  have ha := hab.trans hb
  have hx := w.hits.hit _ ha
  have hy := w.hits.hit _ hb
  have hw : r.Within (before (q a).1) (after (q b).1) :=
    ⟨hx.2.1,(Interior.cyl_before (w.hits.le hab hb)).trans (splice_before_lt_after _).le,
      hy.2.2.1⟩
  obtain ⟨hr,hs,hf⟩ := splice_restrict (cutting Y.1) w.valid (.inl rfl) (.inr (.inl rfl)) hw
  exact f.group w.lines w.samples w.test w.added w.run (w.ordered f hab hb)
    hx.1 hy.1 (w.panels _ ha) (w.panels _ hb) hr
    (by rw [hs,hx.2.2.2]; simp)
    (by rw [hf]; exact w.near hb (.inr (.inl rfl)) (splice_before_lt_after _).le le_rfl)
    (h.cut w.valid)

end Panels

end TetrominoDeposition.Sh.Upright.Crossing
