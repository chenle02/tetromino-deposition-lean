/-
Le Chen. Read a common segment from the larger rise of the two maxima. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.Join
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

lemma Original.rise (o : Original v N r B W C z X f j m p)
    (g : Good v r B W C z b L h X Y) (hr : Room N r z)
    (hn : Maximum (whole N Y) (price f j) ↑n) : h-4*(C*B) ≤ n-m := by
  obtain ⟨q,hq,ha,hc,hs,hv⟩ := g.required.1
  have hi := hs _ (show q.On none q.first from ⟨hq.1,le_rfl,hq.2.2.1⟩)
  have hk := hs _ (show q.On none q.last from ⟨hq.2.1,hq.2.2.1,le_rfl⟩)
  rw [← splice_start g.cutNew hq] at hi
  have hu : 0 ≤ q.centered v := by linarith only [hv,g.unit,g.height]
  obtain ⟨_,_,_,_,hi',hk',hw,hd,_⟩ := o.join_core g hr ⟨hq,ha,hc,hi,hk⟩ hu
  linarith only [hd,hv,charge_upper hn hi' hk' hw]

lemma Original.extract (o : Original v N r B W C z X f j m p)
    (g : Good v r B W C z b L h X Y) (hr : Room N r z)
    (hn : Maximum (whole N Y) (price f j) ↑n) :
    ∃ q, Core z b W Y q ∧ 0 ≤ q.centered v ∧ n-m-4*(C*B) ≤ q.centered v ∧
      q.centered v ≤ L := by
  obtain ⟨w,hw⟩ := (maximum_iff.mp hn).1
  have ht : Contender (whole N Y) (price f j) 0 w :=
    (contender_at hn).mpr ⟨n,hw,(sub_self _).le⟩
  have hd := o.rise g hr hn
  have hs : 0 < n-m := by linarith only [hd,g.height,g.unit]
  obtain ⟨a,c,_,_,_,hq,hv⟩ := o.outer_bound g hr hn ht hs
  rw [sub_zero] at hv
  have hv' : 0 ≤ (w.restrict a c).centered v := by linarith only [hd,g.height,g.unit,hv]
  exact ⟨_,hq,hv',hv,g.required.2.1 _ ⟨hq.1,hq.2.1,hq.2.2.1,o.confined g hr hq hv'⟩⟩

/-- No maximization over arbitrary inner cuts is needed. A winner
from the larger of the two rises already gives enough gain for both. -/
lemma common_segment {d e : Bool → ℝ} {p : Bool → History}
    (o : ∀ j, Original v N r B W C z X f j (d j) (p j))
    (g : Good v r B W C z b L h X Y) (hr : Room N r z)
    (hn : ∀ j, Maximum (whole N Y) (price f j) ↑(e j)) :
    ∃ q, Core z b W Y q ∧ 0 ≤ q.centered v ∧ q.centered v ≤ L ∧
      ∀ j, e j - d j - 4*(C*B) ≤ q.centered v := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => e i - d i)
    Finset.univ_nonempty
  obtain ⟨q,hq,hv,hd,hl⟩ := (o j).extract g hr (hn j)
  exact ⟨q,hq,hv,hl,fun i => le_trans (sub_le_sub (hj i (Finset.mem_univ i)) le_rfl) hd⟩

end TetrominoDeposition.Shells.Count
