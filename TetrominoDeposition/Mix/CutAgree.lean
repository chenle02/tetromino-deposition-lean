/-
Le Chen. Proof of D9 of plan (c), for L:mix-cut-radii: whether a radius is regular depends
only on the launches up to the horizon N. `MostRegular` allows every field that reads the
sample there, so the field can be replaced by one with good clocks at all times.
-/
module

public import TetrominoDeposition.Mix.CutRadiiTarget
import TetrominoDeposition.Shells.Diameter.SplicePersist
import TetrominoDeposition.Shells.Interior.LocalWide
import TetrominoDeposition.Shells.Selected.TraceStrip
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace TetrominoDeposition.Mix

open Cell (AxisZ)
open Exchange
open Shells
open Shells.Count (Rewards Link whole price)

/-- The two fields have the same launches up to the time N. -/
def SameUpTo (N : ℝ) (X Y : AxisZ) : Prop := ∀ t ≤ N, ∀ k, Launch X t k ↔ Launch Y t k

variable {X Y : AxisZ} {v N r w b D₀ B B' η δ t u e D C : ℝ} {z y : ℤ} {f : Rewards}
  {p : Bool → History} {a c : Layer}

lemma SameUpTo.symm (h : SameUpTo N X Y) : SameUpTo N Y X := fun t ht k => (h t ht k).symm

lemma across_same (h : SameUpTo N X Y) (hc : c ≤ after N) {q : History}
    (hq : q.Across X none a c) : q.Across Y none a c :=
  Diameter.splice_persist hq fun t _ hr _ => h t (Interior.time_mono (hr.trans hc)) _

lemma whole_same (h : SameUpTo N X Y) : whole N X = whole N Y :=
  funext fun _ => propext ⟨across_same h le_rfl,across_same h.symm le_rfl⟩

lemma link_same (h : SameUpTo N X Y) (hc : c ≤ after N) {i k : ℤ} {W s : ℝ}
    (hl : Link v b W C s X a c i k) : Link v b W C s Y a c i k :=
  hl.imp fun _ q => ⟨⟨across_same h hc q.1.1,q.1.2⟩,q.2⟩

lemma near_le {x : ℤ} (hN : u + 9*r ≤ N) (hr : 0 < r) (h : NearCylinder r w D u y c x) :
    c ≤ after N := by
  have h1 : c ≤ after (time c) := by
    rcases h.1 with e | e | e
    · exact e.le.trans (Diameter.splice_before_lt_after _).le
    · exact e.le
    · exact absurd rfl e.1
  exact h1.trans (Selected.after_mono (by linarith [(abs_le.mp h.2.1).2]))

lemma refilled_same (h : SameUpTo N X Y) (hr : 0 < r) (hN : u + 9*r ≤ N)
    (hf : Refilled v r w b D B' u y p X) : Refilled v r w b D B' u y p Y := by
  have hl : leaveLayer u r ≤ after N := Selected.after_mono hN
  refine ⟨fun j c x hx => ?_,fun a c x x' hac ha hc q hq => ?_⟩
  · exact ⟨link_same h (near_le hN hr hx) (hf.1 j c x hx).1,link_same h hl (hf.1 j c x hx).2⟩
  · have hc' : c ≤ after N := by
      rcases hc with k | ⟨_,k | k,_⟩
      · exact near_le hN hr k
      · rw [k]
        exact (Diameter.splice_before_lt_after _).le.trans (Selected.after_mono (by linarith))
      · exact k ▸ hl
    exact hf.2 a c x x' hac ha hc q ⟨across_same h.symm hc' hq.1,hq.2⟩

lemma cutPair_same (h : SameUpTo N X Y) (hp : CutPair N t e z X f p) :
    CutPair N t e z Y f p :=
  ⟨fun j => whole_same h ▸ hp.slack j,hp.near,hp.apart⟩

/-- Filling the same fresh clocks keeps the agreement. -/
lemma boxes_same {lo hi : ℝ} (hab : lo ≤ hi) (F : Set ℤ) {Z : AxisZ} (h : SameUpTo N X Y)
    (hX : Safe X Z) (hY : Safe Y Z) : SameUpTo N (fillBox lo hi F X Z) (fillBox lo hi F Y Z) := by
  classical
  intro t ht k
  rw [fill_launch hab F hX,fill_launch hab F hY]
  split
  · rfl
  · exact h t ht k

/-- **A regular radius reads the clocks up to the horizon only.** The fresh field never rings
together with either of the two fields, for almost every ω. -/
theorem regular_same {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Ω → AxisZ} (h : SameUpTo N X Y) (hr : 0 < r) (hN : u + 9*r ≤ N)
    (hX : ∀ᵐ ω ∂P, Safe X (F ω)) (hY : ∀ᵐ ω ∂P, Safe Y (F ω))
    (hR : RegularRadius P F v N r w b D₀ B B' η δ t u z y X f p) :
    RegularRadius P F v N r w b D₀ B B' η δ t u z y Y f p := by
  have hl : leaveLayer u r ≤ after N := Selected.after_mono hN
  refine ⟨hR.sites,hR.costs,fun j q hq => hR.motion j q (whole_same h ▸ hq),
    fun j c x hx => ⟨link_same h (near_le hN hr hx) (hR.joined j c x hx).1,
      link_same h hl (hR.joined j c x hx).2⟩,le_trans ?_ hR.fresh⟩
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hX,hY] with ω h1 h2 hn hf
  exact hn (refilled_same (boxes_same (by linarith) _ h h1 h2) hr hN hf)

end TetrominoDeposition.Mix
