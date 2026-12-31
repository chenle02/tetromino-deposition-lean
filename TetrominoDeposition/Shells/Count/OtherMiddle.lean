/-
Le Chen. Charge the replayed middle between two separately raised old pieces. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.OtherBridge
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

lemma other_charge (g : Good v r B W C z b L h X Y) (hr : Room N r z')
    (o : Original v N r B W C z' X f j m p)
    (hn : Maximum (whole N Y) (price f j) ↑n) (hd : n-m ≤ L + 4*(C*B))
    (hl : L ≤ K*B)
    (hw : Ride v Y (entrance r z') (exitLayer r z') (p.site (entrance r z'))
      (p.site (exitLayer r z')) (q.centered v) q) :
    q.centered v ≤ (K+6*C)*B := by
  obtain ⟨left,right,s,t,hi,hk,he⟩ := o.outer g.cutOld hr
  obtain ⟨l,h₁,_⟩ := left.raise g.replay
  obtain ⟨u,h₂,_⟩ := right.raise g.replay
  have hu := charge_upper hn hi hk ((h₁.join hw g.cutNew).join h₂ g.cutNew)
  linarith only [he,hu,hd,hl]

lemma other_middle (g : Good v r B W C z b L h X Y) (hr : Room N r z')
    (hk : 1 ≤ K) (hl : L ≤ K*B) (o : Original v N r B W C z' X f j m p)
    (hn : Maximum (whole N Y) (price f j) ↑n) (hd : n-m ≤ L + 4*(C*B))
    (hq : whole N Y q) (hs : Traces N p q) :
    Middle v r B W (K+6*C) z' Y q := by
  let a := entrance r z'
  let c := exitLayer r z'
  have hw : q.Within a c := hr.inside hq
  have ha : IsLayer none a := .inl rfl
  have hc : IsLayer none c := .inr (.inl rfl)
  have he : q.site a = p.site a :=
    hs a ha ⟨hq.2.1.symm.trans_le hw.1,hw.2.1.trans (hw.2.2.trans_eq hq.2.2)⟩
  have he' : q.site c = p.site c :=
    hs c hc ⟨hq.2.1.symm.trans_le (hw.1.trans hw.2.1),hw.2.2.trans_eq hq.2.2⟩
  constructor
  · obtain ⟨hv,hi,hj⟩ := splice_restrict g.cutNew hq.1 ha hc hw
    exact other_charge g hr o hn hd hl ⟨hv,hi.trans he,hj.trans he',le_rfl⟩
  · intro d hd' i hi
    obtain ⟨hu,hv⟩ := o.mid.2 d hd' i hi
    change Link _ _ _ _ _ _ a d (q.site a) i ∧ Link _ _ _ _ _ _ d c i (q.site c)
    rw [he,he']
    exact ⟨other_link g hk hu,other_link g hk hv⟩

end TetrominoDeposition.Shells.Count
