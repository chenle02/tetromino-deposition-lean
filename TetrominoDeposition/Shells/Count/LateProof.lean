/-
Le Chen. The late obstruction and compulsory visits after the rise. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.LateUses
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)
open Diameter (splice_restrict)

variable {X Y : AxisZ} {v N r B W C b L h : ℝ} {z : Centre} {f : Rewards}

lemma late (g : Good v r B W C z b L h X Y) (hr : Room N r z)
    (hs : ∀ j, Rising v N r B W C z X Y f h j) :
    (¬ DisjointAt N (8*(C*B)) (z.1+r) Y f) ∧
      ∀ j p, Contender (whole N Y) (price f j) (8*(C*B)) p → Visit r W z p := by
  refine ⟨?_,fun j _ hp => ((hs j).segment g hr hp).1⟩
  rintro ⟨p,he,hp⟩
  obtain ⟨_,hl,a,c,h₁⟩ := (hs false).segment g hr (hp false)
  obtain ⟨_,hr',a',c',h₂⟩ := (hs true).segment g hr (hp true)
  have ht : time c ≤ z.1+b := Interior.time_mono h₁.2.2.1
  exact g.required.2.2.1 ⟨_,_,h₁,h₂,Late.separate he hl hr'
    (by linarith only [ht,g.span,hr.pos])⟩

end TetrominoDeposition.Shells.Count
