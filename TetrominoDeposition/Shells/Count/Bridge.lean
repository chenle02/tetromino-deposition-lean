/-
Le Chen. Put a confined new segment between the two connections. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.LateCore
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

lemma Original.bridge (o : Original v N r B W C z X f j m p)
    (g : Good v r B W C z b L h X Y) (hr : Room N r z)
    (hq : Core z b W Y q) (hv : 0 ≤ q.centered v) :
    ∃ w, Ride v Y (entrance r z) (exitLayer r z) (p.site (entrance r z))
      (p.site (exitLayer r z)) (-(C*B) + q.centered v + -(C*B)) w ∧
      w.Confined none (siteWindow z.2 (C*W)) := by
  obtain ⟨hvalid,ha,hc,hi,hk⟩ := hq
  have ht := Interior.time_mono hvalid.2.2.1
  have hl : z.1 ≤ time q.first := Interior.time_mono ha
  have hu : time q.last ≤ z.1+b := Interior.time_mono hc
  obtain ⟨_,hd,hd'⟩ := link_ride (o.mid.2 _ hvalid.1 _
    (g.place hr.pos ⟨hl,ht.trans hu⟩ hi)).1 g.replay
  obtain ⟨_,he,he'⟩ := link_ride (o.mid.2 _ hvalid.2.1 _
    (g.place hr.pos ⟨hl.trans ht,hu⟩ hk)).2 g.replay
  have hh : Ride v Y q.first q.last q.start q.finish (q.centered v) q :=
    ⟨⟨hvalid,rfl,rfl⟩,rfl,rfl,le_rfl⟩
  have hh' : q.Confined none (siteWindow z.2 (C*W)) := by
    intro d h
    have h' : |(q.site d:ℝ)-z.2| ≤ 3*W := o.confined g hr ⟨hvalid,ha,hc,hi,hk⟩ hv _ h
    exact h'.trans (mul_le_mul_of_nonneg_right (by linarith [g.large]) (by linarith [g.width]))
  exact ⟨_,(hd.join hh g.cutNew).join he g.cutNew,
    (hd.join hh g.cutNew).confine he g.cutNew (hd.confine hh g.cutNew hd' hh') he'⟩

/-- All positions outside the new middle are the original ones. -/
def Keeps (r : ℝ) (z : Centre) (p w : History) :=
  ∀ d, w.On none d → d ≤ entrance r z ∨ exitLayer r z ≤ d → w.site d = p.site d

lemma Keeps.prefix (hu : Keeps r z p w) (hp : whole N X p) (hw : whole N Y w)
    (hd : w.On none a) (ha : a ≤ entrance r z) :
    p.On none a ∧ w.site a = p.site a :=
  ⟨(whole_on hp).mpr ((whole_on hw).mp hd),hu a hd (.inl ha)⟩

end TetrominoDeposition.Shells.Count
