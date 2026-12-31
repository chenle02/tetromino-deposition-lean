/-
Le Chen. Retain disjointness through both layers at the entrance. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.Rise
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)

open Diameter

variable {X Y : AxisZ} {v N r B W C b L h K : ℝ} {z : Centre} {p q : History}
  {a c : Layer} {f : Rewards} {j : Bool}
variable {a' c' : Layer} {i k l : ℤ} {s t m n y : ℝ} {J : Set ℤ}

variable {z' : Centre} {u : ℝ} {w : History}

lemma quiet_prefix (hy : Cutting Y) (hs : ∀ i, ¬ Launch Y t i)
    (hw : whole N Y w) (ha : w.On none a) (ht : time a ≤ t) :
    w.On none (min a (before t)) ∧ w.site (min a (before t)) = w.site a := by
  rcases Selected.layer_dichotomy t ha.1 with hl|hl
  · rw [min_eq_left hl]
    exact ⟨ha,rfl⟩
  have he := le_antisymm (window_stop ht) hl
  subst a
  have hf := (splice_before_lt_after t).le
  rw [min_eq_right hf]
  have hd : w.On none (before t) := (whole_on hw).mpr ⟨.inl rfl,((whole_on hw).mp ha).2⟩
  obtain ⟨h,h₁,h₂⟩ := splice_restrict hy hw.1 hd.1 ha.1 ⟨hd.2.1,hf,ha.2.2⟩
  exact ⟨hd,h₁.symm.trans ((splice_quiet hs h).1.symm.trans h₂)⟩

lemma keeps_early {p w : Bool → History}
    (g : Good v r B W C z b L h X Y) (hr : Room N r z)
    (hp : ∀ j, whole N X (p j)) (hw : ∀ j, whole N Y (w j))
    (hs : ∀ j, Keeps r z (p j) (w j))
    (he : Early (z.1-2*r) (p false) (p true)) :
    Early (z.1-2*r) (w false) (w true) := by
  rintro a ht ⟨ha,ha',heq⟩
  obtain ⟨hl,hl'⟩ := quiet_prefix g.cutNew (g.silent hr.pos) (hw false) ha ht
  obtain ⟨hu,hu'⟩ := quiet_prefix g.cutNew (g.silent hr.pos) (hw true) ha' ht
  obtain ⟨hd,hd'⟩ := (hs false).prefix (hp false) (hw false) hl (min_le_right _ _)
  obtain ⟨hk,hk'⟩ := (hs true).prefix (hp true) (hw true) hu (min_le_right _ _)
  exact he _ ((Interior.time_mono (min_le_left _ _)).trans ht)
    ⟨hd,hk,hd'.symm.trans (hl'.trans (heq.trans (hu'.symm.trans hk')))⟩

lemma Original.nearby (o : Original v N r B W C z X f j m p)
    (g : Good v r B W C z b L h X Y) (hr : Room N r z)
    (hn : Maximum (whole N Y) (price f j) ↑n)
    (hq : Core z b W Y q) (hv : 0 ≤ q.centered v) (hd : n-m-4*(C*B) ≤ q.centered v) :
    ∃ w, whole N Y w ∧ Keeps r z p w ∧
      Contender (whole N Y) (price f j) (8*(C*B)) w ∧ Narrow r W C z w := by
  obtain ⟨w,_,_,_,hi,hk,hw,hl,hs,hb⟩ := o.join_core g hr hq hv
  exact ⟨w,hw.path,hs,charge_lower hn hi hk hw (by linarith only [hd,hl]),hb⟩

end TetrominoDeposition.Shells.Count
