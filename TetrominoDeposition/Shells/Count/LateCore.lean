/-
Le Chen. The rise forces every low-slack path to use a confined segment. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.Outer
public import TetrominoDeposition.Shells.Count.ExcProof
public import TetrominoDeposition.Shells.Count.Test
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)
open Diameter (splice_restrict)

def Rising (v N r B W C : ℝ) (z : Centre) (X Y : AxisZ) (f : Rewards)
    (h : ℝ) (j : Bool) : Prop :=
  ∃ (p : History) (m n : ℝ), Original v N r B W C z X f j m p ∧
    Maximum (whole N Y) (price f j) ↑n ∧ h-4*(C*B) ≤ n-m

variable {X Y : AxisZ} {v N r B W C b L h m : ℝ} {z : Centre}
  {p q : History} {f : Rewards} {j : Bool}

lemma Original.confined (o : Original v N r B W C z X f j m p)
    (g : Good v r B W C z b L h X Y) (hr : Room N r z) (hq : Core z b W Y q)
    (hv : 0 ≤ q.centered v) :
    q.Confined none (siteWindow z.2 (3*W)) := by
  have hl : 0 < L := by linarith only [g.unit,g.height,g.upper]
  have hc : 4*(C*B) ≤ L := by linarith only [g.unit,g.height,g.upper]
  exact exc_confined g.cutOld g.cutNew g.mono g.extra g.width hl hc g.required
    (o.old_segment g.cutOld hr g.span) q hq.1 hq.2.1 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2 hv

lemma Rising.segment (s : Rising v N r B W C z X Y f h j)
    (g : Good v r B W C z b L h X Y) (hr : Room N r z)
    (hq : Contender (whole N Y) (price f j) (8*(C*B)) q) :
    Visit r W z q ∧ q.Valid Y none ∧ ∃ a c,
      Success v z.1 (z.1+b) (3*W) (h-(100*C)*B) z.2 Y (q.restrict a c) := by
  obtain ⟨p,m,n,o,hn,hd⟩ := s
  have hu : 8*(C*B) < n-m := by linarith only [g.height,g.unit,hd]
  obtain ⟨a,c,ha,_,hw,hk,hk'⟩ := o.outer_bound g hr hn hq hu
  have hvalid := (charge_of_contender hn hq v).1.1
  have hscore : h-(100*C)*B ≤ (q.restrict a c).centered v := by
    linarith only [hd,hk',g.unit]
  have hv : 0 ≤ (q.restrict a c).centered v := by
    linarith only [hscore,g.height,g.unit]
  refine ⟨?_,hvalid,a,c,hk.1,hk.2.1,hk.2.2.1,o.confined g hr hk hv,hscore⟩
  have ht : time a ∈ Icc z.1 (z.1+b) :=
    ⟨Interior.time_mono hk.2.1,(Interior.time_mono hw.2.1).trans
      (Interior.time_mono hk.2.2.1)⟩
  exact ⟨a,⟨ha,hw.1,hw.2.1.trans hw.2.2⟩,g.place hr.pos ht hk.2.2.2.1⟩

end TetrominoDeposition.Shells.Count
