/-
Le Chen. The maximum of one class before and after new clocks in a box. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsEnter
public import TetrominoDeposition.Shells.Count.Charge

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange

open Cell (AxisZ Tag)
open Shells
open Shells.Count

variable {X Y : AxisZ} {v N lo hi m : ℝ} {F : Set ℤ} {f : Rewards} {j : Bool}

/-- The outer pieces of a witness of the class j, with their end rewards: `l` up to
the layer `x` and `r` from the layer `y`. -/
structure Outer (v N : ℝ) (X : AxisZ) (f : Rewards) (j : Bool) (x y : Layer) (i k : ℤ)
    (l r : ℝ) : Prop where
  left : ∃ (i₀ : ℤ) (s d : ℝ) (q : History), (f j).1 i₀ = ↑s ∧
    Ride v X (before 0) x i₀ i d q ∧ l ≤ s + d
  right : ∃ (k₀ : ℤ) (t d : ℝ) (q : History), (f j).2 k₀ = ↑t ∧
    Ride v X y (after N) k k₀ d q ∧ r ≤ t + d

variable {x y : Layer} {i k : ℤ} {l r : ℝ}

/-- An old prefix that can be connected to the witness suffix. -/
lemma Outer.before_bound (o : Outer v N X f j x y i k l r) (hx : Cutting X)
    (hm : Maximum (whole N X) (price f j) ↑m) {a : Layer} {i₀ i₁ : ℤ} {s d e : ℝ} {p q : History}
    (hs : (f j).1 i₀ = ↑s) (hp : Ride v X (before 0) a i₀ i₁ d p)
    (hq : Ride v X a y i₁ k (-e) q) : s + d ≤ m - v*N - r + e := by
  obtain ⟨k₀,t,d',w,ht,hw,hr⟩ := o.right
  have h := charge_upper hm hs ht ((hp.join hq hx).join hw hx)
  linarith

/-- An old suffix that can be connected to the witness prefix. -/
lemma Outer.after_bound (o : Outer v N X f j x y i k l r) (hx : Cutting X)
    (hm : Maximum (whole N X) (price f j) ↑m) {c : Layer} {k₀ k₁ : ℤ} {t d e : ℝ} {p q : History}
    (ht : (f j).2 k₀ = ↑t) (hp : Ride v X c (after N) k₁ k₀ d p)
    (hq : Ride v X x c i k₁ (-e) q) : t + d ≤ m - v*N - l + e := by
  obtain ⟨i₀,s,d',w,hs,hw,hl⟩ := o.left
  have h := charge_upper hm hs ht ((hw.join hq hx).join hp hx)
  linarith

/-- The new maximum. Every point of the box is connected in the old system to both
outer pieces at cost e, and a new piece between two points of the box gains at most g. -/
theorem Outer.new_le (o : Outer v N X f j x y i k l r) (hx : Cutting X) (hy : Cutting Y)
    (hag : AgreeOff lo hi F X Y) (h0 : 0 ≤ lo) (hab : lo ≤ hi) (hN : hi ≤ N)
    (hm : Maximum (whole N X) (price f j) ↑m) {e g : ℝ}
    (hin : ∀ a i₁, IsLayer none a → before lo ≤ a → a ≤ after hi → i₁ ∈ F →
      ∃ q, Ride v X a y i₁ k (-e) q)
    (hout : ∀ c (k₁ : ℤ), IsLayer none c → before lo ≤ c → c ≤ after hi → (∃ i ∈ F, |(k₁:ℝ)-i| ≤ 1) →
      ∃ q, Ride v X x c i k₁ (-e) q)
    (hmid : ∀ (p : History) (a c : Layer), p.Across Y none a c → before lo ≤ a → c ≤ after hi →
      p.start ∈ F → (∃ i ∈ F, |(p.finish:ℝ)-i| ≤ 1) → p.centered v ≤ g)
    {p : History} {s t : ℝ} (hp : whole N Y p) (hs : (f j).1 p.start = ↑s)
    (ht : (f j).2 p.finish = ↑t) :
    s + t + p.centered v + v*N ≤ max m (2*m - v*N - l - r + 2*e + g) := by
  have h1 : p.first ≤ before lo := hp.2.1.trans_le (Selected.before_mono h0)
  have h2 : after hi ≤ p.last := (Selected.after_mono hN).trans_eq hp.2.2.symm
  rcases enter hy hag hp.1 h1 h2 hab with hv | ⟨a,c,ha,hc,hw,hla,hch,hsa,hsc,hl,hr⟩
  · exact (charge_upper hm hs ht ⟨⟨hv,hp.2⟩,rfl,rfl,le_rfl⟩).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    obtain ⟨r1,r2,he⟩ := whole_split hy hp ha hc hw v
    obtain ⟨q1,z1,z2⟩ := Diameter.splice_restrict hy hp.1 ha hc hw
    obtain ⟨q,hq⟩ := hin a _ ha hla (hw.2.1.trans hch) hsa
    obtain ⟨q',hq'⟩ := hout c _ hc (hla.trans hw.2.1) hch hsc
    have b1 := o.before_bound hx hm hs
      (p := pre p a) ⟨⟨hl.1,r1.path.2⟩,r1.start,r1.finish,le_rfl⟩ hq
    have b2 := o.after_bound hx hm ht
      (p := post p c) ⟨⟨hr.1,r2.path.2⟩,r2.start,r2.finish,le_rfl⟩ hq'
    have b3 := hmid _ a c q1 hla hch (z1 ▸ hsa) (z2 ▸ hsc)
    linarith

/-- A piece before or after the box is the same in both systems. -/
lemma ride_out (hag : AgreeOff lo hi F X Y) {a c : Layer} {i₀ k₀ : ℤ} {d : ℝ} {p : History}
    (hp : Ride v X a c i₀ k₀ d p) (h : c ≤ before lo ∨ after hi ≤ a) :
    Ride v Y a c i₀ k₀ d p := by
  refine ⟨Diameter.splice_persist hp.path ?_,hp.start,hp.finish,hp.gain⟩
  intro t hl hr e
  refine hag t _ fun q => ?_
  rcases h with h | h
  · exact absurd q.1.1 (not_le.mpr (Interior.cert_after_le_before.mp (hr.trans h)))
  · exact absurd q.1.2 (not_le.mpr (Interior.cert_after_le_before.mp (h.trans hl)))

/-- The witness pieces are kept when the clocks change, if the cuts x, y are off the box. -/
lemma Outer.move (o : Outer v N X f j x y i k l r) (hag : AgreeOff lo hi F X Y)
    (h1 : x ≤ before lo) (h2 : after hi ≤ y) : Outer v N Y f j x y i k l r := by
  obtain ⟨i₀,s,d,q,hs,hq,hl⟩ := o.left
  obtain ⟨k₀,t,d',q',ht,hq',hr⟩ := o.right
  exact ⟨⟨i₀,s,d,q,hs,ride_out hag hq (.inl h1),hl⟩,⟨k₀,t,d',q',ht,ride_out hag hq' (.inr h2),hr⟩⟩

/-- The two pieces with a connection between them give a path of the whole problem. -/
theorem Outer.whole_ge (o : Outer v N Y f j x y i k l r) (hy : Cutting Y) {m' e : ℝ}
    (hm : Maximum (whole N Y) (price f j) ↑m') {q : History} (hq : Ride v Y x y i k (-e) q) :
    l + r + v*N - e ≤ m' ∧ ∀ h, m' - (l + r + v*N - e) ≤ h →
      ∃ p, Contender (whole N Y) (price f j) h p ∧
        (∀ d ∈ Icc x y, p.site d = q.site d) := by
  obtain ⟨i₀,s,d,p,hs,hp,hl⟩ := o.left
  obtain ⟨k₀,t,d',p',ht,hp',hr⟩ := o.right
  have h1 := hp.join hq hy
  have h2 := h1.join hp' hy
  have hu := charge_upper hm hs ht h2
  refine ⟨by linarith,fun h hh => ⟨_,charge_lower hm hs ht h2 (by linarith),fun c hc => ?_⟩⟩
  have hx : before 0 ≤ x := hp.path.2.1 ▸ hp.path.2.2 ▸ hp.path.1.2.2.1
  rw [(h1.sites hp' hy).1 c ⟨hx.trans hc.1,hc.2⟩,(hp.sites hq hy).2 c hc]

end TetrominoDeposition.Exchange
