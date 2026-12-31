/- Le Chen. The traded pieces see exactly the same launches in the two assignments. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Optimize

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.SquareMatch.Join

open Shells Exchange Anchor
open Shells.Lines (Datum Allowed)
open Exchange.Match (stripStart stripSpan stripLines owner assigned seen hole)
open Cell (Tag fillAt)
open Shells.Variables (Scales Readers radius side assign)
open Cell (AxisZ Copies)
open Cuts (Data)

universe u

open Exchange.Match (Bounds Radii Sizes)
variable {E : Bounds} {c : Radii E} {ξ ξ' : ℝ} {f : c.Wide ξ} {g : f.Fine ξ'} {a : g.Last}
  {S : Scales} {v r D h R : ℝ} {s sk sl t : Board} {q qk ql : Bool → History}
  {b bk bl : Bool → ℝ}
  {X : AxisZ} {Q : Set (ℝ × Tag)} {σ a₀ a₁ : Fin 4 → ℝ} {z : Walk} {J : Bool}

open Shells.Variables (time_mono nearTime nearSite earlier before_layer after_layer
  on_first on_last before_after)
open Shells.CuttingPlanarity
open Refill (cost)

namespace Stage
variable (P : Stage a S v r D h R σ sk sl t X Q qk ql bk bl)
include P

variable {d : Layer} {i j : ℤ} {l m : ℝ} {p u : History}

lemma old_same (hp : sl.Tame J (ξ*S.B r) (8*r) (c.D₀*S.W r) p)
    {x y : Layer} (he : (west r ≤ x ∧ y ≤ lo r h) ∨ (hi r h ≤ x ∧ y ≤ east r)) :
    Match.SeesSame sl.axis t.axis p x y := by
  obtain ⟨_,hr,_,hf⟩ := hp
  intro a ha hb j
  obtain ⟨h₁,h₂⟩ := P.inner_band he ha hb
  have ht : nearTime (8*r) (before a) := h₂.trans (by linarith [P.size.r_pos])
  have o := P.inner.small.orig
  have hd := on_box (s := sl) hr.1 o.room.1 o.room.2.1 (before_layer _ _) ht
  exact (P.inner_eq h₁ h₂ ((hf _ hd ht).trans_lt (mul_lt_mul_of_pos_right
    (c.box.1.trans_le P.hD) P.hW)) j).symm

lemma active {d : Layer} (hp : t.Runs J p l) (hd : IsLayer none d)
    (hl : west r ≤ d) (hu : d ≤ east r) : p.On none d :=
  on_box (s := t) hp.1 P.span.1 P.span.2 hd (box_band hl hu)

end Stage

variable {P : Stage a S v r D h R σ sk sl t X Q qk ql bk bl}

namespace Passage
variable (m : Passage P z J)
include m

lemma new_same_left {p : History} {l : ℝ} {d : Layer} (hp : t.Runs J p l)
    (hl : ∀ u, p.On none u → time u < 0 → z.left.site u = p.site u)
    (hd : west r ≤ d) : Match.SeesSame t.axis sl.axis p d (lo r h) := by
  intro x hx hy i
  obtain ⟨h₁,h₂⟩ := P.inner_band (.inl ⟨hd,le_rfl⟩) hx hy
  have hn : x ≤ -(h*r) := time_mono hy
  have hb := hd.trans hx
  have hu : before x ≤ east r :=
    Interior.cyl_before (by linarith [P.hr,P.size.r_pos])
  have hc := P.active hp (before_layer _ _) hb hu
  have hn' : time (before x) < 0 := hn.trans_lt (neg_neg_of_pos P.hr)
  have hm := m.left_on (before_layer _ _) (time_mono hb) hn'.le
  rw [← hl _ hc hn',← m.left_site hm]
  exact P.inner_eq h₁ h₂ (lt_of_le_of_lt (m.controlled.1.1 _ hm (m.left_time hm))
    (mul_lt_mul_of_pos_right (by linarith [P.room_left,c.L₀_one]) P.hW)) i

lemma new_same_right {p : History} {l : ℝ} {d : Layer} (hp : t.Runs J p l)
    (hl : ∀ u, p.On none u → 0 < time u → z.right.site u = p.site u)
    (hd : d ≤ east r) : Match.SeesSame t.axis sl.axis p (hi r h) d := by
  intro x hx hy i
  obtain ⟨h₁,h₂⟩ := P.inner_band (.inr ⟨le_rfl,hd⟩) hx hy
  have hn : h*r ≤ x := time_mono hx
  have he := hy.trans hd
  have hb : west r ≤ before x := Interior.cyl_before (by linarith [P.hr,P.size.r_pos])
  have hu := (before_after x).le.trans he
  have hc := P.active hp (before_layer _ _) hb hu
  have hn' : 0 < time (before x) := P.hr.trans_le hn
  have hm : m.rightHalf.On none (before x) :=
    ⟨before_layer _ _,Walk.flip hn',hu.trans m.east_le⟩
  rw [← hl _ hc hn',← m.right_site hm]
  exact P.inner_eq h₁ h₂ (lt_of_le_of_lt (m.controlled.2.1 _ hm (m.right_time hm))
    (mul_lt_mul_of_pos_right (by linarith [P.room_left,c.L₀_one]) P.hW)) i

end Passage

end TetrominoDeposition.Sh.SquareMatch.Join
