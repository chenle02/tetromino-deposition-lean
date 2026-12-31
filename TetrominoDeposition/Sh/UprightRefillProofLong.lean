/-
Le Chen. T:sh-order, I13 R2. L:sh-i13. Original witnesses and motion of every competing
near path, with one control constant. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofLongBand

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill

open Graphical Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v
open Cell (AxisZ)
open Exchange.Moments (carry carry_site carry_restrict carry_on time_move)
open Shells.Variables (nearTime nearSite Visit)
open Films (Sees)
variable {d : Data} {S : Scales} {o : Cut} {m : Counts} {p : History}
  {J : Bool} {X : AxisZ} {r v L C D₀ δ ε : ℝ}

lemma Ready.control {l : ℝ} (h : Ready d S o r L) (hm : good m)
    (hx : Sees (pivot d (origin o)) o.2 m X)
    (hl : Swaps.LongPaths X none v r (S.W r) (S.B r) 60 D₀ C δ ε (d.n^(8:ℝ)))
    (hp : d.near m J l p) (hle : l ≤ S.B r)
    (hi : |(p.site (probe d o):ℝ) - o.2| ≤ D₀*S.W r) :
    Checks d o v r (C*S.W r) (C*S.B r) (δ*r) (ε*S.W r) p := by
  let s := pivot d (origin o)
  have hq := (Box.near_iff hm).mp hp
  have ht := h.probe_at
  have hv : Visit (carry s o.2 p) none (60*r) (D₀*S.W r) := by
    refine ⟨_,carry_on (h.on_band hq.1 ⟨ht.1,ht.2.trans (by linarith [h.radius])⟩),
      near_pivot ht (by linarith [h.radius]),?_⟩
    rwa [nearSite,carry_site,Int.cast_sub]
  have hd : (carry s o.2 p).duration = d.H := by
    rw [Films.duration,History.duration,hq.1.2.1,hq.1.2.2]
    change -(↑(0:Time):ℝ) - -(d.H:ℝ) = _
    simp
  have hf := abs_le.mp (floor_error o)
  refine h.checks hq.1 (hl _ _ _ (h.tickets J) _ ?_ (hd.le.trans h.height) ?_ ?_
    (hx.competes hm hq hle) hv)
  · rw [hd]; linarith [h.start,h.stop,h.radius]
  · change time (moveLayer s p.first) ≤ 0
    rw [time_move,hq.1.2.1]
    change -(d.H:ℝ) + ((d.H:ℝ) - (origin o).1) ≤ 0
    linarith [h.start,h.radius]
  · change 0 ≤ time (moveLayer s p.last)
    rw [time_move,hq.1.2.2]
    change 0 ≤ -(↑(0:Time):ℝ) + ((d.H:ℝ) - (origin o).1)
    rw [NNReal.coe_zero]
    linarith [h.stop,h.radius]

lemma Ready.original {D : ℝ} {w : Bool → History} (h : Ready d S o r L) (hD₀ : 1 ≤ D₀)
    (hm : good m) (hx : Sees (pivot d (origin o)) o.2 m X)
    (hl : Swaps.LongPaths X none v r (S.W r) (S.B r) 60 D₀ C δ ε (d.n^(8:ℝ)))
    (hw : WitnessPair d m o L w) :
    (boxAt d S D o r).Original o m v D₀ C δ ε w := by
  have hs := distances o h.radius h.width
  have hw' : 1 ≤ D₀*S.W r := one_le_mul_of_one_le_of_one_le hD₀ h.width
  simp only [Box.Original,boxAt]
  refine ⟨hs.1,hs.2,h.start,h.stop,?_,?_⟩
  · intro j
    have ht : (d.atCut m o).Through j L (w j) := by
      cases j
      · exact hw.2.1
      · exact hw.1
    have hi : |((w j).site (probe d o):ℝ) - o.2| ≤ D₀*S.W r := by
      change |((w j).site (pre (d.atCut m o).r):ℝ) - o.2| ≤ _
      rw [ht.2.1]
      cases j
      · change |(↑(o.2+1:ℤ):ℝ)-o.2| ≤ _
        simpa using hw'
      · change |(o.2:ℝ)-o.2| ≤ _
        rw [sub_self,abs_zero]
        exact zero_le_one.trans hw'
    have hc := h.control hm hx hl (J := j) ht.1 h.allowance hi
    exact ⟨hc.1,fun a b ha hb hab => (hc.2 a b ha hb hab).1⟩
  intro j q hn hconf a b ha hb hab
  have ht := h.probe_at
  have hi := hconf _ ⟨ht.1,ht.2.trans (by linarith [h.radius])⟩
  have hc := h.control hm hx hl hn le_rfl hi
  have ha' : band d o.1 (55*r) a := ⟨ha.1,ha.2.trans (by linarith [h.radius])⟩
  have hb' : band d o.1 (55*r) b := ⟨hb.1,hb.2.trans (by linarith [h.radius])⟩
  rcases le_total a b with he|he
  · rw [abs_sub_comm]
    exact (hc.2 a b ha' hb' he).2 (by linarith [(abs_le.mp hab).1])
  · exact (hc.2 b a hb' ha' he).2 (abs_le.mp hab).2

end TetrominoDeposition.Sh.Upright.Refill
