/-
Le Chen. The joining proposition. Each original system has its tests and its witnesses at
all triples, the lines come from the witnesses at the small radius, and for one assignment the
comparison paths, the reconstruction and the regions give the agreement of the arrays. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.MatchGlueAxis
public import TetrominoDeposition.Exchange.MatchTests
public import TetrominoDeposition.Exchange.MatchInputs
public import TetrominoDeposition.Exchange.MatchAllowed
public import TetrominoDeposition.Exchange.MatchAgree
public import TetrominoDeposition.Exchange.MatchCompared
public import TetrominoDeposition.Exchange.MatchExterior

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange.Match

open Cell (AxisZ Copies Tag fillAt)
open Shells Shells.Variables Shells.Lines

variable {E : Bounds} {c : Radii E} {ξ ξ' : ℝ} {f : c.Wide ξ} {g : f.Fine ξ'} {a : g.Last}
  {S : Scales} {v r D h R : ℝ} {s sk sl t : System} {q qk ql : Bool → History}
  {b bk bl : Bool → ℝ}

/-- An original system with its witnesses q, of offers b, at the triples of the constants: for
the lines, the window, the motion near the cut and the rebuilding. -/
structure Equipped (a : g.Last) (S : Scales) (v r D h R : ℝ) (s : System) (q : Bool → History)
    (b : Bool → ℝ) : Prop where
  regular : RegularAxis s.axis
  pass : ∀ o, AllPass g S v r D h R s.axis o
  small : Outside S v r c.D₀ ξ ξ' f.w a.τ R c.K₁ (E.bound c.K₁ 1) (E.d c.K₁ 1 f.η₁) f.η₁ s q b
  window : Outside S v r c.D₀ ξ ξ' f.w a.τ R c.K (E.bound c.K 1) (E.d c.K 1 f.ηc) f.ηc s q b
  motion : Outside S v r c.D₀ ξ ξ' f.w a.τ R c.K (E.bound c.K 1) (E.d c.K 1 g.η') g.η' s q b
  middle : Outside S v r c.D₀ ξ ξ' f.w a.τ R c.K (E.bound c.K 1) (E.d c.K 1 g.η) g.η s q b

theorem equip (hz : Sizes g S r) (h1 : ξ ≤ 1) (h' : ξ' ≤ ξ) (hX : RegularAxis s.axis)
    (hO : Original S r c.D₀ ξ ξ' f.w a.τ R s) (hT : Tested E (g.tests D) S v r h R s.axis) :
    ∃ q b, Equipped a S v r D h R s q b := by
  have hW : 0 ≤ S.W r := zero_le_one.trans hz.one
  have P := fun o => all_pass hT hz.r_pos.le hW o
  have hτ : a.τ ≤ ξ := (a.lines h1 h' D).2.2.2.2.1
  obtain ⟨q,b,hq⟩ := hasWitnesses S v r c.D₀ ξ ξ' f.w a.τ R c.K₁ _ _ _ s hz.r_pos hz.one
    hz.B_pos.le (hτ.trans h1) c.wit₁ hO (P none).witness.long
  have small : Outside S v r c.D₀ ξ ξ' f.w a.τ R c.K₁ (E.bound c.K₁ 1) (E.d c.K₁ 1 f.η₁) f.η₁
      s q b := ⟨hO,hq,(P none).offsets.conn,(P none).offsets.long,
    ⟨hz.r_pos,hW,hz.B_pos.le,(E.d_pos c.one₁ le_rfl f.pos₁).le,E.d_quarter _ _ _⟩,⟨hτ,h1⟩,
    c.tame₁⟩
  have hK : c.K₁ ≤ c.K := by linarith [c.sites,c.ends,c.one₁]
  exact ⟨q,b,hX,P,small,
    small.at_triple hK (P none).window.conn (P none).window.long
      (E.d_pos c.K_one le_rfl f.posc).le (E.d_quarter _ _ _) c.tame.1 c.tame.2,
    small.at_triple hK (P none).motion.conn (P none).motion.long
      (E.d_pos c.K_one le_rfl g.pos').le (E.d_quarter _ _ _) c.tame.1 c.tame.2,
    small.at_triple hK (P none).middle.conn (P none).middle.long
      (E.d_pos c.K_one le_rfl g.pos).le (E.d_quarter _ _ _) c.tame.1 c.tame.2⟩

/-- The lines of the four strips that one original gives. In an assignment (k,k') strips 1 and 4
use those of k, strips 2 and 3 those of k'. -/
def chosen (S : Scales) (v r : ℝ) (s : System) (q : Bool → History) (b : Bool → ℝ) :
    ∀ i : Fin 4, Fin (stripLines i) → Datum :=
  drawnLines S v r (tail v (q true) 0) (tail v (q true) 0) s s q q b b meetAt 0

namespace Equipped

variable (e : Equipped a S v r D h R s q b) (hz : Sizes g S r) (h1 : ξ ≤ 1) (h' : ξ' ≤ ξ)
include e hz h1 h'

theorem allowed (i : Fin 4) : Allowed c.Dc f.δs (stripSpan i) (chosen S v r s q b i) := by
  have hW : 0 < S.W r := zero_lt_one.trans_le hz.one
  have h2 : 2 ≤ E.d c.K₁ 1 f.η₁*S.W r := by
    have := hz.lines
    unfold Radii.Wide.δs at this
    linarith
  obtain ⟨-,-,h3,h4,-⟩ := a.lines h1 h' D
  have hτ := a.posτ.le
  have hη := f.pos₁.le
  fin_cases i
  · exact allowed₁ e.regular hz.B_pos hW e.small h2 h3 hτ hη c.sites c.offsets le_rfl h4
  · exact allowed₂ e.regular hz.B_pos hW e.small h2 h3 hτ hη c.sites c.offsets le_rfl h4
  · exact allowed₃ hz.B_pos hW e.small h2 h3 hη _ c.sites c.offsets
  · exact allowed₄ hz.B_pos hW e.small h2 h3 hη _ c.sites c.offsets

/-- The offsets at the inner ends of the lines. -/
theorem offsets (J : Bool) : |leadAt S v r (tail v (q true) 0) s q b J (-(r/2))| ≤ c.Dc ∧
    |aft v (S.B r) (tail v (q true) 0) (q true) (r/2)| ≤ c.Dc := by
  have hW : 0 < S.W r := zero_lt_one.trans_le hz.one
  have hr := hz.r_pos
  have h2 : 2 ≤ E.d c.K₁ 1 f.η₁*S.W r := by
    have := hz.lines
    unfold Radii.Wide.δs at this
    linarith
  obtain ⟨-,-,h3,-⟩ := a.lines h1 h' D
  have k : |r/2| = r/2 := abs_of_pos (by linarith)
  exact ⟨(datum_bounds hz.B_pos hW e.small h2 h3 f.pos₁.le c.offsets J
      (by rw [abs_neg,k]; linarith) (by rw [abs_neg,k]; linarith)).2.1,
    (datum_bounds hz.B_pos hW e.small h2 h3 f.pos₁.le c.offsets true
      (by rw [k]; linarith) (by rw [k]; linarith)).2.2⟩

omit h1 h' in
theorem compared (h0 : 0 < h) (hh : h ≤ g.h₀) :
    Compared s v r (S.W r) (S.B r) h f.w a.ω (classCost s v) := by
  obtain ⟨k1,k2,k3,k4,k5,k6,-,k7⟩ := a.at_window hz hh
  exact compared_same hz.B_pos e.window e.motion (e.pass none).window.paths
    (e.pass none).window.returns (zero_le_one.trans hz.one) k1 k2 k3 h0
    (hh.trans g.sixteenth.le) k4 k5 k6 k7

end Equipped

/-- What the glue uses of one assignment: X are the filled clocks, Q the additions seen. -/
structure Assigned (S : Scales) (v r D h : ℝ) (e Hc : ℝ) (σ : Fin 4 → ℝ) (sk sl t : System)
    (X : AxisZ) (Q : Set (ℝ × Tag)) (l : ∀ i : Fin 4, Fin (stripLines i) → Datum) : Prop where
  same : t.hor = sk.hor ∧ t.list = sk.list ∧ t.cut = sk.cut
  regular : RegularAxis X
  finite : Q.Finite
  adds : ∀ x z, Launch t.axis x z ↔ Launch X x z ∨ (x,z) ∈ Q
  strip : ∀ q ∈ Q, ∃ i, q.1 ∈ strips r i
  box : ∀ q ∈ Q, |q.1| ≤ 2*r ∧ |(q.2.1:ℝ)| ≤ D*S.W r
  outside : ∀ x (z : Tag), ¬ (|x| ≤ r ∧ |(z.1:ℝ)| ≤ D*S.W r) →
    (Launch X x z ↔ Launch sk.axis x z)
  inside : ∀ y (j : ℤ) i, h*r ≤ |y| → |y| ≤ r/2 → |(j:ℝ)| < D*S.W r →
    (Launch X y (j,i) ↔ Launch sl.axis y (j,i))
  follows : ∀ i j, Follows S v (stripStart r i) r (stripSpan i) e (σ i) (l i j) t.axis
  single : ∀ i, Lines.Single S v (stripStart r i) r (stripSpan i) e (σ i) Hc (l i)
    {q ∈ Q | q.1 ∈ strips r i} t.axis

lemma strip_between {x : ℝ} {i : Fin 4} (hx : x ∈ strips r i) :
    r/2 < |x| ∧ |x| < 2*r := by
  obtain ⟨h1,h2⟩ := hx
  fin_cases i <;> simp [stripStart,stripSpan] at h1 h2
  · exact ⟨lt_abs.mpr (.inr (by linarith)),abs_lt.mpr ⟨by linarith,by linarith⟩⟩
  · exact ⟨lt_abs.mpr (.inr (by linarith)),abs_lt.mpr ⟨by linarith,by linarith⟩⟩
  · exact ⟨lt_abs.mpr (.inl (by linarith)),abs_lt.mpr ⟨by linarith,by linarith⟩⟩
  · exact ⟨lt_abs.mpr (.inl (by linarith)),abs_lt.mpr ⟨by linarith,by linarith⟩⟩

/-- The lines of the assignment, from the witnesses of the two originals. -/
abbrev joint (S : Scales) (v r : ℝ) (sk sl : System) (qk ql : Bool → History)
    (bk bl : Bool → ℝ) : ∀ i : Fin 4, Fin (stripLines i) → Datum :=
  drawnLines S v r (tail v (qk true) 0) (tail v (ql true) 0) sk sl qk ql bk bl meetAt 0

section One

variable {σ : Fin 4 → ℝ} {X : AxisZ} {Q : Set (ℝ × Tag)}
  (ek : Equipped a S v r D h R sk qk bk) (el : Equipped a S v r D h R sl ql bl)
  (A : Assigned S v r D h a.e (c.Hc D) σ sk sl t X Q (joint S v r sk sl qk ql bk bl))
  (hz : Sizes g S r) (hD : c.D₁ ≤ D) (h1 : ξ ≤ 1) (h' : ξ' ≤ ξ) (h0 : 0 < h) (hh : h ≤ g.h₀)
include ek el A hz hD h1 h' h0 hh

/-- The comparison paths of the changed system, at a triple (K,1,η₂) of test 1. -/
theorem Assigned.compared (P : ∀ o, AllPass g S v r D h R X o) :
    Compared t v r (S.W r) (S.B r) h f.w a.ω
      (fun J => classCost sk v J - (∑ i, σ i)*S.B r) ∧
    Compared t v r (S.W r) (S.B r) h 0 a.ζ
      (fun J => classCost sk v J - (∑ i, σ i)*S.B r) := by
  have hr := hz.r_pos
  have hW : 0 < S.W r := zero_lt_one.trans_le hz.one
  have h16 := hh.trans g.sixteenth.le
  have h16' := mul_le_mul_of_nonneg_right h16 hr.le
  have f₁ : ∀ J, Follows S v (-(2*r)) r 1 a.e (σ 0)
      (line₁ S v r (tail v (qk true) 0) sk qk bk meetAt J) t.axis := by
    rintro (_|_)
    exacts [A.follows 0 (1 : Fin 2),A.follows 0 (0 : Fin 2)]
  have f₂ : ∀ J, Follows S v (-r) r (1/2) a.e (σ 1)
      (line₂ S v r (tail v (ql true) 0) sl ql bl meetAt J) t.axis := by
    rintro (_|_)
    exacts [A.follows 1 (1 : Fin 2),A.follows 1 (0 : Fin 2)]
  have outer : ∀ y, 2*r ≤ |y| → ∀ x, (Launch sk.axis y x ↔ Launch t.axis y x) := by
    intro y hy x
    rw [A.adds,A.outside y x fun k => by linarith [k.1],or_iff_left]
    intro hq
    obtain ⟨i,hi⟩ := A.strip _ hq
    exact (strip_between hi).2.not_ge hy
  have quiet : ∀ y, |y| ≤ r/2 → ∀ z, (Launch X y z ↔ Launch t.axis y z) := by
    intro y hy z
    rw [A.adds,or_iff_left]
    intro hq
    obtain ⟨i,hi⟩ := A.strip _ hq
    exact (strip_between hi).1.not_ge hy
  have inner : ∀ y (j : ℤ) i, h*r ≤ |y| → |y| ≤ r/2 → |(j:ℝ)| < D*S.W r →
      (Launch sl.axis y (j,i) ↔ Launch t.axis y (j,i)) := fun y j i k1 k2 k3 =>
    (A.inside y j i k1 k2 k3).symm.trans (quiet y k2 _)
  have ret {η₂ : ℝ} (H : Returns X none v r (S.W r) (S.B r) c.K h η₂) :
      Returns t.axis none v r (S.W r) (S.B r) c.K h η₂ :=
    returns_congr (fun y hy => quiet y (by linarith)) H
  have hL := (hz.ranges hD).2.1
  have hA := fun J => a.carried h1 h' (el.offsets hz h1 h' J).1 (el.offsets hz h1 h' J).2
  obtain ⟨k1,k2,k3,k4,k5,k6,k7,-⟩ := a.at_window hz hh
  obtain ⟨l1,l2,l3,l4,l5,-⟩ := a.at_zero hz h0 hh
  exact ⟨compared_changed hz.B_pos hW ek.window el.window el.motion A.same.2.1 A.same.2.2
      A.same.1 f₁ f₂ (A.follows 2 (0 : Fin 1))
      (A.follows 3 (0 : Fin 1)) outer inner (el.pass none).window.paths
      (el.pass none).carry.paths hL (fun J => (hA J).1) (ret (P none).window.returns) k1 k2 k3
      h0 h16 k4 k5 k6 k7,
    compared_changed hz.B_pos hW ek.middle el.middle el.motion A.same.2.1 A.same.2.2
      A.same.1 f₁ f₂ (A.follows 2 (0 : Fin 1))
      (A.follows 3 (0 : Fin 1)) outer inner (el.pass none).middle.paths
      (el.pass none).carry.paths hL (fun J => (hA J).2) (ret (P none).middle.returns) l1 k2 l2
      h0 h16 l3 k5 l4 l5⟩

/-- The reconstruction in the original of the clocks near the cut. -/
theorem Assigned.rebuilt (P : ∀ o, AllPass g S v r D h R X o)
    (hσ : ∀ i, 10*c.Hc D ≤ σ i)
    (hl : ∀ i, Allowed c.Dc f.δs (stripSpan i) (joint S v r sk sl qk ql bk bl i)) :
    Rebuilt sl t v r (S.W r) (S.B r) ξ h a.ζ (g.η₀+g.η) c.L₀
      (fun J => classCost sk v J - (∑ i, σ i)*S.B r) := by
  have hr := hz.r_pos
  have hW : 0 < S.W r := zero_lt_one.trans_le hz.one
  have hDc : |(-c.Dc)| ≤ c.Dc := by rw [abs_neg,abs_of_pos (by linarith [c.two])]
  obtain ⟨m1,m2,m3,m4,m5,m6⟩ := hz.ranges hD
  obtain ⟨M,M1,M2,M3,M4⟩ := marks hr.le A.finite A.adds A.regular ek.regular A.outside A.box m5
  obtain ⟨n1,n2,-⟩ := a.lines h1 h' D
  obtain ⟨p1,p2,p3,p4,p5,p6⟩ := a.found h1 h'
  obtain ⟨q1,q2,q3,q4,q5,q6,q7,q8,q9⟩ := a.rebuilt h1 h' hh hDc hDc
  have hL : 1 ≤ E.bound (D+2) 1 := E.one_le (by linarith [c.K_one]) le_rfl
  exact changed_rebuilt ek.middle el.middle hz.B_pos hW A.same A.finite A.adds A.strip M1 M2 M3
    (fun x z hx => A.outside x z fun k => hx.not_ge k.1) A.inside ⟨hl,A.single⟩
    (fun i q hq hi => ⟨hq,hi⟩) M4 (fun o => (P o).box.paths) (ek.pass none).box.paths
    (fun o => (ek.pass o).box.conn) m4 (by linarith) (by linarith) hσ n2
    (fun o => (P o).between.paths) (fun o => (P o).joins.paths) (fun o => (P o).middle.paths)
    (el.pass none).middle.returns p1 (by linarith) a.posτ.le a.pose.le (by linarith [c.two])
    q2 p2 p3 p4 p5 p6 q9 q3 q4 q5 q6 h0 (hh.trans g.sixteenth.le) g.pos₀.le g.join g.seven q7
    q8 m1 le_rfl le_rfl

/-- The agreement of the arrays, and the best values, for one assignment. -/
theorem Assigned.agree {L : ℝ} (P : ∀ o, AllPass g S v r D h R X o) (hξ' : 0 < ξ')
    (hσ : ∀ i, 10*c.Hc D ≤ σ i)
    (hl : ∀ i, Allowed c.Dc f.δs (stripSpan i) (joint S v r sk sl qk ql bk bl i))
    (ht : t.Admissible) (hL : 0 < L) (hLτ : 5*L ≤ a.τ*S.B r) :
    Agrees (windows S r D h f.w) L sl t ∧
      ∀ J, |t.best J - sk.best J - (∑ i, σ i)*S.B r| ≤ S.B r := by
  have hr := hz.r_pos
  have hW : 0 < S.W r := zero_lt_one.trans_le hz.one
  obtain ⟨m1,m2,m3,m4,m5,m6⟩ := hz.ranges hD
  obtain ⟨z1,z2,z3,z4,z5,z6⟩ := a.arrays h'
  obtain ⟨ct,ct₀⟩ := A.compared ek el hz hD h1 h' h0 hh P
  have rb := A.rebuilt ek el hz hD h1 h' h0 hh P hσ hl
  obtain ⟨g1,g2⟩ := same_region hr h0.le A.adds A.strip A.inside
  obtain ⟨o1,o2,-⟩ := ek.small.orig.room
  have hc := A.same.2.2
  have hrest : t.rest = sk.rest := by
    unfold System.rest
    rw [A.same.1,hc]
  have hD₀ : c.D₀ < D := c.box.1.trans_le hD
  have hL₀ := c.L₀_one
  obtain ⟨H1,H2⟩ := arraysAgree S v r D c.D₀ ξ ξ' f.w a.τ R c.K₁ h a.ω a.ζ (g.η₀+g.η) c.L₀ D L
    sl t ql bl _ hr hW hz.B_pos h0 (hh.trans g.sixteenth.le) hξ' h' h1 a.posτ.le z3 z1 z4 z2
    (add_pos g.pos₀ g.pos).le hz.window z5 f.quarter (by linarith) c.one₀ hD₀ (by linarith) m6
    hL hLτ el.small.orig el.small.wit
    (fun J u y b hu hs hb ht hx => range_near el.small.orig hr (el.pass none).visits.long hW.le
      c.visit hu hs hb ht (hx.trans (mul_le_mul_of_nonneg_right (by linarith) hW.le)))
    ht (by rw [hc]; exact o1) (by rw [hrest]; exact o2) g1 g2 (el.compared hz h0 hh) ct ct₀ rb
  refine ⟨H1,fun J => ?_⟩
  have hζ : a.ζ*S.B r ≤ S.B r := mul_le_of_le_one_left hz.B_pos.le (by linarith [a.posτ])
  have := H2 J
  rw [classCost,classCost,hrest,hc,← abs_neg] at this
  refine le_trans (le_of_eq ?_) (this.trans hζ)
  congr 1
  ring

end One

/-- `Joined`, the joining proposition at one choice of the constants and one radius. -/
theorem joined (hD : c.D₁ ≤ D) (h1 : ξ ≤ 1) (hξ' : 0 < ξ') (h' : ξ' ≤ ξ) (h0 : 0 < h)
    (hh : h ≤ g.h₀) (hz : Sizes g S r) {σ : Fin 4 → ℝ} (hσ : ∀ i, 10*c.Hc D ≤ σ i) :
    Joined E (g.tests D) S v c.Dc c.D₀ D ξ ξ' f.w h a.τ f.δs (c.Hc D) a.e r σ := by
  intro Z L R s hZ hL hLτ hs hT
  have hr := hz.r_pos
  have hW : 0 < S.W r := zero_lt_one.trans_le hz.one
  have h16 := hh.trans g.sixteenth.le
  have eq (m : Bool) : ∃ q b, Equipped a S v r D h R (s m) q b := by
    refine equip hz h1 h' (by rw [(hs m).1]; exact hZ m) (hs m).2 ?_
    rw [(hs m).1,← assigned_self (S := S) (r := r) (D := D)]
    exact (hT m m).2.2
  choose q b he using eq
  refine ⟨fun i m => chosen S v r (s m) (q m) (b m) i,fun i m => (he m).allowed hz h1 h' i,
    fun Z' F pts hA hF hLn k k' t ht t1 t2 t3 t4 => ?_⟩
  have hf (m : Bool) : RegularAxis (side m (fillAt (hole S r D h) Z F)) := by
    rw [← assigned_self (S := S) (r := r) (D := D)]
    exact (hF m m).1
  have el (i : Fin 4) : chosen S v r (s (owner i k k')) (q (owner i k k')) (b (owner i k k')) i =
      joint S v r (s k) (s k') (q k) (q k') (b k) (b k') i := by
    fin_cases i <;> rfl
  have A : Assigned S v r D h a.e (c.Hc D) σ (s k) (s k') t
      (assigned S r D (fillAt (hole S r D h) Z F) k k') (seen S r D pts k k')
      (joint S v r (s k) (s k') (q k) (q k') (b k) (b k')) := {
    same := ⟨t1,t2,t3⟩
    regular := (hF k k').1
    finite := hA.seen_finite
    adds := fun x z => by rw [t4]; exact hA.launch hZ hf hr h0.le h16 x z
    strip := hA.seen_in
    box := hA.seen_box hW.le
    outside := fun x z hx => by
      rw [(hs k).1]
      exact filled_outside hZ hf hr h0.le h16 x z hx
    inside := fun y j i k1 k2 k3 => by
      rw [(hs k').1]
      refine hole_agrees hZ hf hr.le h0.le ?_ ?_ k k1 (by linarith) k3.le
      · have := (hT k' k').2.1
        rwa [assigned_self] at this
      · have := (hF k' k').2.1
        rwa [assigned_self] at this
    follows := fun i j => by
      rw [t4,← el]
      exact (hLn k k' i).1 j
    single := fun i => by
      rw [t4,← el]
      exact (hLn k k' i).2 }
  exact A.agree (he k) (he k') hz hD h1 h' h0 hh
    (fun o => all_pass (hF k k').2.2 hr.le hW.le o) hξ' hσ
    (fun i => el i ▸ (he (owner i k k')).allowed hz h1 h' i) ht hL hLτ

/-- The joining proposition, for all scales of the book. -/
theorem joiningSupply : JoiningSupply := fun _ _ hS =>
  joining_of hS fun _ _ _ hD _ _ h1 _ _ hξ' h' _ _ h0 hh _ _ hz _ hσ =>
    joined hD h1 hξ' h' h0 hh hz hσ

end TetrominoDeposition.Exchange.Match
