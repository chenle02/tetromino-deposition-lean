/-
Le Chen. Carry every other pair of witnesses through one insertion. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.OtherMiddle
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)
open Diameter (splice_restrict)

variable {X Y : AxisZ} {v N r B W C b L h K m n : ℝ} {z z' : Centre} {p q : History}
  {a c : Layer} {f : Rewards} {j : Bool}

lemma other_path (g : Good v r B W C z b L h X Y) (hr : Room N r z')
    (hk : 1 ≤ K) (hl : L ≤ K*B) (o : Original v N r B W C z' X f j m p)
    (hn : Maximum (whole N Y) (price f j) ↑n) (hd : n-m ≤ L + 4*(C*B)) :
    ∃ q, Traces N p q ∧ whole N Y q ∧
      Contender (whole N Y) (price f j) ((K+6*C)*B) q ∧
      Narrow r W (K+6*C) z' q ∧ Middle v r B W (K+6*C) z' Y q := by
  obtain ⟨hp,s,t,hi,hk',he⟩ := charge_of_contender o.top o.near v
  have hu : Ride v X (before 0) (after N) p.start p.finish (p.centered v) p :=
    ⟨hp,rfl,rfl,le_rfl⟩
  obtain ⟨q,hq,hs⟩ := hu.raise g.replay
  refine ⟨q,hs,hq.path,charge_lower hn hi hk' hq ?_,other_narrow g hk o hq.path hs,
    other_middle g hr hk hl o hn hd hq.path hs⟩
  linarith only [he,hl,hd,g.unit]

lemma other_evidence (g : Good v r B W C z b L h X Y) (hr : Room N r z') (hk : 1 ≤ K)
    (hl : L ≤ K*B)
    (hmax : ∀ j, ∃ m n : ℝ, Maximum (whole N X) (price f j) ↑m ∧
      Maximum (whole N Y) (price f j) ↑n ∧ n-m ≤ L + 4*(C*B))
    (he : Evidence v N r B W C z' X f) : Evidence v N r B W (K+6*C) z' Y f := by
  obtain ⟨p,hearly,hp⟩ := he
  choose m n hm hn hd using hmax
  have ho (j) : Original v N r B W C z' X f j (m j) (p j) :=
    ⟨hm j,(hp j).1,(hp j).2.1,(hp j).2.2⟩
  choose q hs hq hu using fun j => other_path g hr hk hl (ho j) (hn j) (hd j)
  refine ⟨q,?_,hu⟩
  rintro d ht ⟨h₁,h₂,he⟩
  obtain ⟨ha,hb⟩ := trace_on (ho false).path (hq false) (hs false) h₁
  obtain ⟨hc,hd'⟩ := trace_on (ho true).path (hq true) (hs true) h₂
  exact hearly d ht ⟨ha,hc,hb.symm.trans (he.trans hd')⟩

end TetrominoDeposition.Shells.Count
