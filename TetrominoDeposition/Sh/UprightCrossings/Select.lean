/-
Le Chen. T:sh-order, I13e–g. D2. Selected additions and the clocks they determine. Book,
Chapter 20. Adapts Sh.AnchorCrossings.Select.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Insert
public import TetrominoDeposition.Shells.Lines.Boxes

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

variable {u u' : ℕ → ℝ} {U : p.Idx → Points} {X Y : Clock}

def Samples (p : Panels) (U : p.Idx → Points) : Prop :=
  ∀ b, (U b).Finite ∧ ∀ q ∈ U b, q.1 ∈ Ioo (p.region b).lo (p.region b).hi ∧
    q.2.1 ∈ (p.region b).sites ∧ q.2.2 = true

def Single (p : Panels) (U : p.Idx → Points) (X : Clock) : Prop :=
  ∀ b, ∃ Y, Adds (U b) X Y ∧ p.success b Y.1

lemma Samples.fin (h : p.Samples U) (l : Datum) (u : ℕ → ℝ) : (p.changes l u U).Finite := by
  refine (Set.finite_iUnion (fun b => (h b).1)).subset ?_
  rintro q ⟨b,_,_,hq⟩
  exact mem_iUnion.mpr ⟨b,hq⟩

lemma Samples.inside (h : p.Samples U) (hs : 0 < p.s) {b : p.Idx} {q : ℝ × Tag}
    (hq : q ∈ U b) : p.face b.1 < q.1 ∧ q.1 < p.face b.1 + p.s := by
  have ho : p.face b.1 + 3*p.s/8 < q.1 ∧ q.1 < p.face b.1 + 5*p.s/8 :=
    ((h b).2 q hq).1
  constructor <;> linarith

lemma Samples.unique (h : p.Samples U) (hs : 0 < p.s)
    {b b' : p.Idx} {q q' : ℝ × Tag} (hq : q ∈ U b) (hr : q' ∈ U b')
    (ht : q.1 = q'.1) : b.1 = b'.1 := by
  obtain ⟨ha,hb⟩ := h.inside hs hq
  obtain ⟨hc,hd⟩ := h.inside hs hr
  rw [ht] at ha hb
  exact Fin.ext (Lines.panel_unique hs hc hd ha.le hb.le)

lemma Samples.draw (h : p.Samples U) (hs : 0 < p.s) (hx : p.Single U X)
    (l : Datum) (u : ℕ → ℝ) : ∃ Y, Adds (p.changes l u U) X Y := by
  apply realize X (h.fin l u)
  · rintro q ⟨b,_,_,hq⟩ hz
    obtain ⟨Z,hz',_⟩ := hx b
    have ht := (hz'.2 q.1 q.2).mpr (.inr hq)
    rw [hz] at ht
    exact Selected.zero_quiet _ _ ht
  · rintro q ⟨b,_,_,hq⟩
    obtain ⟨Z,hz,_⟩ := hx b
    exact hz.1 q hq
  · rintro q ⟨b,hb,hc,hq⟩ r ⟨b',hb',hc',hr⟩ ht
    have he := h.unique hs hq hr ht
    have he' : b = b' := by
      rw [he] at hb hc
      exact Prod.ext he (Prod.ext (Subtype.ext (hb.trans hb'.symm)) (hc.trans hc'.symm))
    subst b'
    obtain ⟨Z,hz,_⟩ := hx b
    exact (show More X.1 Z.1 (U b) from ⟨(h b).1,hz.2,Z.2⟩).eq_of_time hq hr ht

lemma Samples.prefix (h : p.Samples U) (hs : 0 < p.s) {j : ℕ}
    (hu : ∀ i < j, u i = u' i) {q : ℝ × Tag} (ht : q.1 ≤ p.face j) :
    q ∈ p.changes l u U ↔ q ∈ p.changes l u' U := by
  have eq : ∀ b, q ∈ U b → p.selected l u b.1 = p.selected l u' b.1 := by
    intro b hb
    have h₁ := (h.inside hs hb).1.trans_le ht
    have h₂ : (b.1.val:ℝ) < j := lt_of_mul_lt_mul_right (lt_of_add_lt_add_left h₁) hs.le
    unfold selected
    rw [hu _ (Nat.cast_lt.mp h₂)]
  constructor
  · rintro ⟨b,hi,he,hb⟩
    exact ⟨b,hi,he.trans (eq b hb),hb⟩
  · rintro ⟨b,hi,he,hb⟩
    exact ⟨b,hi,he.trans (eq b hb).symm,hb⟩

def chosen (p : Panels) (l : Datum) (u : ℕ → ℝ) (j : ℕ)
    (hj : j < p.K) (hg : p.nearest l j ∈ p.grid) : p.Idx :=
  (⟨j,hj⟩,⟨p.nearest l j,hg⟩,p.selected l u j)

lemma Samples.within (h : p.Samples U) (hs : 0 < p.s) {j : ℕ}
    (hj : j < p.K) (hg : p.nearest l j ∈ p.grid) {q : ℝ × Tag}
    (h₁ : p.face j ≤ q.1) (h₂ : q.1 ≤ p.face j+p.s) :
    q ∈ p.changes l u U ↔ q ∈ U (p.chosen l u j hj hg) := by
  constructor
  · rintro ⟨b,hi,he,hb⟩
    obtain ⟨ha,hb'⟩ := h.inside hs hb
    have hx : j = b.1.val := Lines.panel_unique hs ha hb' h₁ h₂
    have eq : b = p.chosen l u j hj hg := by
      rw [← hx] at hi he
      exact Prod.ext (Fin.ext hx.symm) (Prod.ext (Subtype.ext hi) he)
    rwa [← eq]
  · exact fun hq => ⟨_,rfl,rfl,hq⟩

lemma Samples.panel (h : p.Samples U) (hs : 0 < p.s) {j : ℕ}
    (hj : j < p.K) (hg : p.nearest l j ∈ p.grid)
    (ha : Adds (p.changes l u U) X Y)
    {Z : Clock} (hz : Adds (U (p.chosen l u j hj hg)) X Z)
    {a b : Layer} (h₁ : p.face j ≤ time a) (h₂ : time b ≤ p.face j+p.s)
    (r : History) : r.Across Y.1 none a b ↔ r.Across Z.1 none a b := by
  have eq : ∀ t, a ≤ before t → after t ≤ b → ∀ e,
      Launch Y.1 t (r.site (before t),e) ↔ Launch Z.1 t (r.site (before t),e) := by
    intro t ht ht' e
    rw [ha.2,hz.2]
    exact or_congr Iff.rfl (h.within hs hj hg (h₁.trans (Interior.time_mono ht))
      ((Interior.time_mono ht').trans h₂))
  exact ⟨fun hr => Diameter.splice_persist hr eq,
    fun hr => Diameter.splice_persist hr fun t ht ht' e => (eq t ht ht' e).symm⟩

end Panels

end TetrominoDeposition.Sh.Upright.Crossing
