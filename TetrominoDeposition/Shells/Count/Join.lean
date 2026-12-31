/-
Le Chen. Preserve both original tails with their prices and positions. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.Bridge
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

lemma Original.join_core (o : Original v N r B W C z X f j m p)
    (g : Good v r B W C z b L h X Y) (hr : Room N r z)
    (hq : Core z b W Y q) (hv : 0 ≤ q.centered v) :
    ∃ (w : History) (s t d : ℝ), (f j).1 p.start = ↑s ∧ (f j).2 p.finish = ↑t ∧
      Ride v Y (before 0) (after N) p.start p.finish d w ∧
      m + q.centered v - 4*(C*B) ≤ s+t+d+v*N ∧
      Keeps r z p w ∧ Narrow r W C z w := by
  let a := entrance r z
  let c := exitLayer r z
  obtain ⟨e,he,he'⟩ := o.bridge g hr hq hv
  obtain ⟨hl,hu,s,t,hi,hk,hd⟩ := o.outer g.cutOld hr
  obtain ⟨l,hl',hl''⟩ := hl.raise g.replay
  obtain ⟨u,hu',hu''⟩ := hu.raise g.replay
  let w := (l.join e).join u
  have hlm := hl'.join he g.cutNew
  have htotal := hlm.join hu' g.cutNew
  have hw : whole N Y w := htotal.path
  have hv' := hr.inside o.path
  obtain ⟨h₁,h₂⟩ := hl'.sites he g.cutNew
  obtain ⟨h₃,h₄⟩ := hlm.sites hu' g.cutNew
  have hs : Keeps r z p w := by
    intro d h
    have ht : d ∈ Icc (before 0) (after N) :=
      ⟨hw.2.1.symm.trans_le h.2.1,h.2.2.trans_eq hw.2.2⟩
    rintro (h'|h')
    · have hmem : d ∈ Icc (before 0) a := ⟨ht.1,h'⟩
      exact (h₃ _ ⟨ht.1,h'.trans hv'.2.1⟩).trans ((h₁ _ hmem).trans
        ((hl'' d h.1 hmem).trans ((g.cutOld.1 _ _ o.path.1 _ _ o.path.1.1
          (show IsLayer none a from .inl rfl) ⟨le_rfl,hv'.1,hv'.2.1.trans hv'.2.2⟩).2
            d ⟨o.path.2.1.trans_le ht.1,h'⟩)))
    · have hmem : d ∈ Icc c (after N) := ⟨h',ht.2⟩
      exact (h₄ _ hmem).trans ((hu'' d h.1 hmem).trans
        ((g.cutOld.1 _ _ o.path.1 c _ (.inr (.inl rfl)) o.path.1.2.1
          ⟨hv'.1.trans hv'.2.1,hv'.2.2,le_rfl⟩).2 d ⟨h',ht.2.trans_eq o.path.2.2.symm⟩))
  refine ⟨w,s,t,_,hi,hk,htotal,by linarith only [hd],hs,?_⟩
  intro d h ht
  by_cases hf : d ≤ a ∨ c ≤ d
  · rw [hs d h hf]
    exact o.band d ((whole_on o.path).mpr ((whole_on hw).mp h)) ht
  push Not at hf
  have hm : d ∈ Icc a c := ⟨hf.1.le,hf.2.le⟩
  have hd' : before 0 ≤ d := hw.2.1.symm.trans_le h.2.1
  have heq : w.site d = e.site d := (h₃ _ ⟨hd',hm.2⟩).trans (h₂ _ hm)
  rw [heq]
  exact he' d ⟨h.1,he.path.2.1.trans_le hm.1,hm.2.trans_eq he.path.2.2.symm⟩

end TetrominoDeposition.Shells.Count
