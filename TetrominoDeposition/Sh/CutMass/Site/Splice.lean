/- Le Chen. V.4. Splicing ordinary square histories at two meetings.
The history restrictions use Shells.Selected.Rally, with payments recomputed
from the number of decisions on the three subintervals. -/
module

public import TetrominoDeposition.Sh.Anchor.Extremes
public import TetrominoDeposition.Shells.Selected.RallyReplace
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Site

open Graphical Shells Anchor

open Shells.Selected.Rally
open Shells.CuttingPlanarity (cutting)

variable {n : Counts} {u a b v : Layer} {p q : History}

lemma split_three (hp : path n u v p) (ha : IsLayer none a) (hb : IsLayer none b)
    (hl : u ≤ a) (hab : a ≤ b) (hr : b ≤ v) :
    pay p = pay (p.restrict u a) + pay (p.restrict a b) + pay (p.restrict b v) := by
  have hw := within hp le_rfl (hl.trans hab) hr
  have hu := start_layer hp
  have h := cutting (axis n)
  have h₁ := (h.1 p none hp.1 u b hu hb hw).1
  have h₂ := pay_split (n := n) h₁ (on_path (n := n) h₁ ha ⟨hl,hab⟩)
  rw [nested h hp.1 hu hb hw ⟨le_rfl,hl.trans hab⟩ hab,
    nested h hp.1 hu hb hw ⟨hl,hab⟩ le_rfl] at h₂
  rw [pay_split hp (on_path hp hb ⟨hl.trans hab,hr⟩),h₂]

private lemma from_winner {A : Sources} (hq : wins n A u v q)
    (hp : path n u v p) (he : p.start = q.start) : pay p ≤ pay q := by
  obtain ⟨_,⟨i,hi,rfl⟩,hs⟩ := hq.2
  exact le_of_add_le_add_left (hs.2 ⟨p,hp,i,he.trans hi,rfl⟩)

lemma replace_between {A : Sources} {l c r : Layer} (hp : path n u v p) (hq : wins n A u v q)
    (ha : p.MeetsAt q none a) (hb : p.MeetsAt q none b)
    (hl : l ≤ a) (hc : c ∈ Icc a b) (hr : b ≤ r) (hv : r ≤ v) :
    ∃ w, path n u v w ∧ w.start = p.start ∧ w.site c = q.site c ∧ pay p ≤ pay w ∧
      w.restrict u l = p.restrict u l ∧ w.restrict r v = p.restrict r v := by
  have h := cutting (axis n)
  have hu := hp.2.1.symm.trans_le ha.1.2.1
  have hv' := hr.trans hv
  have hab := hc.1.trans hc.2
  have hwp := within hp hu hab hv'
  have hwq := within hq.1 hu hab hv'
  obtain ⟨ha',_,e₁⟩ := ha
  obtain ⟨hb',_,e₂⟩ := hb
  obtain ⟨h₁,h₂,h₃⟩ := Diameter.splice_restrict h hp.1 ha'.1 hb'.1 hwp
  obtain ⟨h₄,h₅,h₆⟩ := Diameter.splice_restrict h hq.1.1 ha'.1 hb'.1 hwq
  obtain ⟨z,hz,hs,_,_,z₁,z₂,z₃⟩ := replace_middle h hq.1 hwq h₁ (h₂.trans e₁) (h₃.trans e₂)
  have hmax := from_winner hq hz hs
  obtain ⟨w,hw,hi,_,_,w₁,w₂,w₃⟩ :=
    replace_middle h hp hwp h₄ (h₅.trans e₁.symm) (h₆.trans e₂.symm)
  refine ⟨w,hw,hi,same_site h hw.1 hq.1.1 ha'.1 hb'.1 (within hw hu hab hv') hwq w₂ hc,?_,?_,?_⟩
  · have split {x : History} (hx : path n u v x) := split_three hx ha'.1 hb'.1 hu hab hv'
    rw [split hz,split hq.1,z₁,z₂,z₃] at hmax
    rw [split hp,split hw,w₁,w₂,w₃]
    linarith only [hmax]
  · have hin : u ∈ Icc u a := ⟨le_rfl,hu⟩
    rw [← nested h hw.1 (start_layer hw) ha'.1
      (within hw le_rfl hu (hab.trans hv')) hin hl,w₁]
    exact nested h hp.1 (start_layer hp) ha'.1
      (within hp le_rfl hu (hab.trans hv')) hin hl
  · have hin : r ∈ Icc b v := ⟨hr,hv⟩
    rw [← nested h hw.1 hb'.1 (end_layer hw)
      (within hw (hu.trans hab) hv' le_rfl) hin le_rfl,w₃]
    exact nested h hp.1 hb'.1 (end_layer hp)
      (within hp (hu.trans hab) hv' le_rfl) hin le_rfl

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Site
