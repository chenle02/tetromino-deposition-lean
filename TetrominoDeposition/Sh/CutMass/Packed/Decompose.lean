/- Le Chen. A4. From Shells/Count/Exc{Extra,Decompose,Part}. Closed insertion band and square
payments for every decision. -/
module

public import TetrominoDeposition.Shells.Count.ExcLoss
public import TetrominoDeposition.Sh.CutMass.Packed.Launch
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed

open Graphical Shells Anchor
open Shells.Variables (Scales)

open Cell (AxisZ Tag)
open Diameter (splice_restrict splice_start splice_before_lt_after)
open Shells.Count.Exc (Portion extra step step_window first_exit last_entry length_pos length_cut near wide edge_distance)
open Addition (gain)

namespace Exc

variable {X Y : AxisZ} {t u b y W : ℝ} {p q : History} {a : Layer}

lemma added_sites (hy : Cutting Y)
    (hn : ∀ t z, Launch Y t z → ¬ Launch X t z →
      t ∈ Icc u (u+b) ∧ z.1 ∈ siteWindow y W)
    (hp : p.Valid Y none) (ht : t ∈ extra X Y p) :
    t ∈ Icc u (u+b) ∧ p.site (before t) ∈ siteWindow y (W+1) ∧
      p.site (after t) ∈ siteWindow y (W+1) := by
  obtain ⟨hl,hr,e,h,h'⟩ := ht
  obtain ⟨hs,hi⟩ := hn _ _ h h'
  refine ⟨hs,?_,step_window hi (Shells.Count.Exc.step hy hp hl hr)⟩
  change |(p.site (before t) : ℝ)-y| ≤ W at hi
  exact hi.trans (le_add_of_nonneg_right zero_le_one)

lemma exc_decompose (hy : Cutting Y) (hm : ∀ t z, Launch X t z → Launch Y t z)
    (hn : ∀ t z, Launch Y t z → ¬ Launch X t z →
      t ∈ Icc u (u+b) ∧ z.1 ∈ siteWindow y W)
    {p : History} (hp : p.Valid Y none) :
    p.Valid X none ∨ ∃ a c, IsLayer none a ∧ IsLayer none c ∧ p.Within a c ∧
      before u ≤ a ∧ c ≤ after (u+b) ∧
      p.site a ∈ siteWindow y (W+1) ∧ p.site c ∈ siteWindow y (W+1) ∧
      (p.restrict p.first a).Valid X none ∧ (p.restrict c p.last).Valid X none := by
  by_cases he : (Shells.Count.Exc.extra X Y p).Nonempty
  · obtain ⟨s,hs⟩ := Shells.Count.Exc.lower (Shells.Count.Exc.extra_finite hp X) he
    obtain ⟨t,ht⟩ := Shells.Count.Exc.upper (Shells.Count.Exc.extra_finite hp X) he
    have hst := (Selected.before_mono (hs.2 ht.1)).trans (splice_before_lt_after t).le
    have ha : IsLayer none (before s) := .inl rfl
    have hc : IsLayer none (after t) := .inr (.inl rfl)
    have hl := hs.1.1
    have hr := ht.1.2.1
    obtain ⟨h₁,h₂,_⟩ := added_sites hy hn hp hs.1
    obtain ⟨h₃,_,h₄⟩ := added_sites hy hn hp ht.1
    refine .inr ⟨_,_,ha,hc,⟨hl,hst,hr⟩,Selected.before_mono h₁.1,
      Selected.after_mono h₃.2,h₂,h₄,?_,?_⟩
    · exact Shells.Count.Exc.old_cut hy hm hp hp.1 ha ⟨le_rfl,hl,hst.trans hr⟩ fun _ h _ h' =>
        (Interior.cert_after_le_before.mp h').not_ge (hs.2 h)
    · exact Shells.Count.Exc.old_cut hy hm hp hc hp.2.1 ⟨hl.trans hst,hr,le_rfl⟩ fun _ h h' _ =>
        (Interior.cert_after_le_before.mp h').not_ge (ht.2 h)
  · exact Or.inl (Shells.Count.Exc.old_of_empty hm hp he)

lemma add_join (ha : p.last = q.first) (v : ℝ) :
    gain v (p.join q) = gain v p + gain v q := by
  simp only [gain,Anchor.pay_join]
  dsimp only [History.join]
  rw [ha]
  ring

lemma add_cut (h : Cutting X) (hp : p.Valid X none) (ha : p.On none a) (v : ℝ) :
    gain v p = gain v (p.restrict p.first a) + gain v (p.restrict a p.last) := by
  rw [← add_join rfl,h.2.1 _ _ hp _ ha]

end Exc

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed
