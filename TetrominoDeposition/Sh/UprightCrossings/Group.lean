/-
Le Chen. T:sh-order, I13e–g. D3. Price of a group, with the two old connections and all
stays charged. Book, Chapter 20. Adapts Sh.AnchorCrossings.Group.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.Bundle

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

def Run (p : Panels) (z : Fin k → Datum) (u : Fin k → ℕ → ℝ) (δ : ℝ)
    (U : p.Idx → Points) (X : Clock) : Prop :=
  ∀ i, (∀ j ≤ p.K, |u i j-p.aim (z i) j| ≤ 3*p.b.R₂*p.S.B p.s) ∧
    ∃ Z, Adds (p.changes (z i) (u i) U) X Z ∧ ∀ j ≤ p.K, p.minimum δ (z i) Z.1 j (u i j)

structure InPanel (p : Panels) (j : ℕ) (q : ℝ × Tag) : Prop where
  bound : j < p.K
  left : p.face j < q.1
  right : q.1 < p.face j+p.s

lemma Samples.location (hs : p.Samples U) (hp : 0 < p.s)
    {q : ℝ × Tag} (hq : q ∈ p.bundle z u U) : ∃ j, p.InPanel j q := by
  obtain ⟨i,b,-,-,h⟩ := mem_iUnion.mp hq
  exact ⟨b.1,b.1.isLt,(hs.inside hp h).1,(hs.inside hp h).2⟩

lemma Fit.enter (f : p.Fit c C δ) (hl : p.Admits l) (hs : p.Samples U)
    (hi : p.input c X.1) {a : ℕ → ℝ} (ha : Adds (p.changes l a U) X Y)
    {j : ℕ} {q : ℝ × Tag} (hj : p.InPanel j q) (hq : q ∈ p.changes l a U) {x : ℤ}
    (he : |(x:ℝ)-q.2.1| ≤ 1) :
    p.Leg l δ Y (before (p.face j)) (p.port l j) (before q.1) x p.toll := by
  have hg := f.grid hl hj.bound
  have hh := (hs.within f.hs hj.bound hg hj.left.le hj.right.le).mp hq
  have hp := hs.hit_point hh (k := before q.1) (.inl rfl) rfl he
  have hr := (hi.2.2.1 j hj.bound _ hg _ x hp _ (f.ends hl j).1).1
  exact f.lift hl hs ha (j := j) le_rfl hj.right.le hr

lemma Fit.aim_linear (f : p.Fit c C δ) (l : Datum) (j : ℕ) :
    p.aim l j = (-p.rate+l.2.2*p.S.B p.r/p.K)*j := by
  have hr := f.hBr
  have hk : (0:ℝ) < p.K := Nat.cast_pos.mpr f.hK
  unfold aim rate gain
  field_simp

lemma Fit.rate_gain (f : p.Fit c C δ) : p.rate*p.K = p.gain*p.S.B p.r := by
  unfold rate gain
  rw [div_mul_cancel₀ _ f.hBr.ne']
  ring

lemma Fine.group (f : p.Fine c C δ e H θ) (hz : Allowed p.D δ p.d z)
    (hs : p.Samples U) (hi : p.input c X.1) (ha : Adds (p.bundle z u U) X Y)
    (hr : p.Run z u δ U X) {a b : ℕ} (hab : a ≤ b) {q w : ℝ × Tag}
    (hq : q ∈ p.bundle z u U) (hw : w ∈ p.bundle z u U)
    (h₁ : p.InPanel a q) (h₂ : p.InPanel b w) {r : History}
    (hp : r.Across Y.1 none (before q.1) (after w.1))
    (hs₁ : |(r.start:ℝ)-q.2.1| ≤ 1) (hs₂ : |(r.finish:ℝ)-w.2.1| ≤ 1)
    {i : Fin k} (ht : p.tube (z i) e r) :
    (z i).2.2*p.S.B p.r/p.K*((b:ℝ)-a+1)-p.loss ≤
      cost p.v r + p.rate*((b:ℝ)-a+1) := by
  obtain ⟨hu,Z,hz',hm⟩ := hr i
  have ht' : p.tube (z i) (δ/10) r := fun d hd => (ht d hd).trans f.relax
  have hx : p.Close (z i) (δ/10) q.1 r.start := by
    rw [← site_initial hp.1]
    have hc := ht' r.first ⟨hp.1.1,le_rfl,hp.1.2.2.1⟩
    change p.Close (z i) (δ/10) (time r.first) _ at hc
    rw [hp.2.1] at hc ⊢; exact hc
  have hy : p.Close (z i) (δ/10) w.1 r.finish := by
    have hc := ht' r.last ⟨hp.1.2.1,hp.1.2.2.1,le_rfl⟩
    change p.Close (z i) (δ/10) (time r.last) _ at hc
    unfold History.finish
    rw [hp.2.2] at hc ⊢; exact hc
  have hl : p.Admits (z i) := hz.1 i
  have enter := f.enter hl hs hi hz' h₁ (f.label hz hs hq hs₁ hx) hs₁
  have leave := f.leave hl hs hi hz' h₂.bound w (f.label hz hs hw hs₂ hy)
    h₂.left.le h₂.right _ hs₂
  have cross : p.Leg (z i) δ Z (before q.1) r.start (after w.1) r.finish (cost p.v r) :=
    ⟨r,(f.same hz hs ha hz' ht').mp hp,rfl,rfl,ht',le_rfl⟩
  have first : p.Leg (z i) δ Z (before p.a) (p.site (z i) 0)
      (before (p.face a)) (p.port (z i) a) (u i a) := by
    obtain ⟨s,h,hx',hy',hts,he⟩ := (hm a h₁.bound.le).1
    exact ⟨s,h,hx',hy',hts,he.ge⟩
  obtain ⟨s,h,ha',hb',hc',hd'⟩ := ((first.append enter).append cross).append leave
  have comp : u i (b+1) ≤ cost p.v s :=
    (hm _ h₂.bound).2 ⟨s,by rw [face_succ]; exact h,ha',hb',hc',rfl⟩
  have hg := Lines.group (U := u i) (a := a) (c := b+1) (K := p.K)
    (E := 3*p.b.R₂*p.S.B p.s) (L := p.toll) (g := cost p.v r)
    (σ := -p.rate+(z i).2.2*p.S.B p.r/p.K) (Nat.le_succ_of_le hab) h₂.bound
    (fun j hj => by rw [← f.aim_linear]; exact hu j hj)
    (by unfold toll at *; linarith only [comp,hd'])
  push_cast at hg
  unfold toll at hg
  unfold loss
  linarith only [hg]

end Panels

end TetrominoDeposition.Sh.Upright.Crossing
