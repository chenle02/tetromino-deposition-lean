/-
Le Chen. T:sh-order, I13e–g. D3. One disjoint selection, usable in every system. Book,
Chapter 20. Adapts Sh.AnchorCrossings.Bundle.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Placed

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

def family (p : Panels) (z : Fin k → Datum) (u : Fin k → ℕ → ℝ) : Finset p.Idx :=
  Finset.univ.filter fun b => ∃ i, (b.2.1:ℤ) = p.nearest (z i) b.1 ∧
    b.2.2 = p.selected (z i) (u i) b.1

def bundle (p : Panels) (z : Fin k → Datum) (u : Fin k → ℕ → ℝ)
    (U : p.Idx → Points) : Points := ⋃ i, p.changes (z i) (u i) U

lemma bundle_eq : p.bundle z u U = ⋃ b ∈ p.family z u, U b := by
  ext q
  simp only [bundle,Set.mem_iUnion,changes,Set.mem_ofPred_eq,family,
    Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun ⟨i,b,h₁,h₂,h₃⟩ => ⟨b,⟨i,h₁,h₂⟩,h₃⟩,fun ⟨b,⟨i,h₁,h₂⟩,h₃⟩ =>
    ⟨i,b,h₁,h₂,h₃⟩⟩

lemma Fine.apart (f : p.Fine c C δ e H θ) (hz : Allowed p.D δ p.d z) :
    ∀ b ∈ p.family z u, ∀ b' ∈ p.family z u, b ≠ b' → (p.region b).apart (p.region b') := by
  intro b hb b' hb' hne
  have sep (a d : p.Idx) (h : a.1 < d.1) : (p.region a).hi ≤ (p.region d).lo := by
    have ht := (face_mono f.hs).monotone (show a.1.val+1 ≤ d.1.val from h)
    rw [face_succ] at ht
    change p.face a.1+5*p.s/8 ≤ p.face d.1+3*p.s/8
    linarith [f.hs]
  rcases lt_trichotomy b.1 b'.1 with h|h|h
  · exact .inl (sep b b' h)
  · refine .inr (.inr (Set.disjoint_left.mpr ?_))
    intro x hx hx'
    obtain ⟨i,hi,h₁⟩ := (Finset.mem_filter.mp hb).2
    obtain ⟨j,hj,h₂⟩ := (Finset.mem_filter.mp hb').2
    have close (a : p.Idx) (ha : x ∈ (p.region a).sites) (t : Fin k)
        (ht : (a.2.1:ℤ) = p.nearest (z t) a.1) :
        p.Close (z t) (δ/10) (p.face a.1) x := by
      have hh : |(x:ℝ)-p.x (p.nearest (z t) a.1)| ≤ p.Dbox*p.w+1 := by
        rw [← ht]
        exact le_trans (show |(x:ℝ)-p.x a.2.1| ≤ p.Dbox*p.w+0 from ha) (by linarith)
      exact le_trans (f.enlarged (hz.1 t) le_rfl (by linarith [f.hs]) hh)
        (by linarith [f.relax,f.he])
    have a := close b hx i hi
    rw [h] at a hi h₁
    have ha : p.a ≤ p.face b'.1 := by
      simpa [face] using (face_mono f.hs).monotone (Nat.zero_le b'.1.val)
    have he := f.separate hz ha (f.le_end b'.1.isLt.le) a (close b' hx' j hj)
    subst j
    exact hne (Prod.ext h (Prod.ext (Subtype.ext (hi.trans hj.symm)) (h₁.trans h₂.symm)))
  · exact .inr (.inl (sep b' b h))

lemma Samples.total (hs : p.Samples U) (ha : Adds (p.bundle z u U) X Y) :
    More X.1 Y.1 (p.bundle z u U) :=
  ⟨Set.finite_iUnion (fun i => hs.fin (z i) (u i)),ha.2,Y.2⟩

lemma Fine.label (f : p.Fine c C δ e H θ) (hz : Allowed p.D δ p.d z)
    (hs : p.Samples U) {q : ℝ × Tag} (hq : q ∈ p.bundle z u U) {i : Fin k}
    {x : ℤ} (hx : |(x:ℝ)-q.2.1| ≤ 1) (ht : p.Close (z i) (δ/10) q.1 x) :
    q ∈ p.changes (z i) (u i) U := by
  obtain ⟨j,hj⟩ := mem_iUnion.mp hq
  obtain ⟨ha,hb,hc⟩ := f.close_hit (hz.1 j) hs hj hx
  have h := f.separate hz ha hb ht (j := j) (le_trans hc (by linarith [f.relax,f.he]))
  rwa [h]

lemma Fine.same (f : p.Fine c C δ e H θ) (hz : Allowed p.D δ p.d z)
    (hs : p.Samples U) (ha : Adds (p.bundle z u U) X Y) {i : Fin k} {Z : Clock}
    (hb : Adds (p.changes (z i) (u i) U) X Z) {r : History} {a b : Layer}
    (ht : p.tube (z i) (δ/10) r) :
    r.Across Y.1 none a b ↔ r.Across Z.1 none a b := by
  have eq (hr : r.first = a) (hr' : r.last = b) (t : ℝ) (h₁ : a ≤ before t)
      (h₂ : after t ≤ b) (g : Bool) :
      Launch Y.1 t (r.site (before t),g) ↔ Launch Z.1 t (r.site (before t),g) := by
    rw [ha.2,hb.2]
    have hc := ht (before t) ⟨.inl rfl,hr.trans_le h₁,
      ((Diameter.splice_before_lt_after t).le.trans h₂).trans_eq hr'.symm⟩
    exact or_congr Iff.rfl ⟨fun h => f.label hz hs h (x := r.site (before t)) (by simp) hc,
      fun h => mem_iUnion.mpr ⟨i,h⟩⟩
  exact ⟨fun h => Diameter.splice_persist h (eq h.2.1 h.2.2),
    fun h => Diameter.splice_persist h fun t h₁ h₂ g => (eq h.2.1 h.2.2 t h₁ h₂ g).symm⟩

end Panels

end TetrominoDeposition.Sh.Upright.Crossing
