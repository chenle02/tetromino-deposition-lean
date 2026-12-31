/- Le Chen. V.2. A fixed offer controls suffix and middle replacements. -/
module

public import TetrominoDeposition.Sh.CutMass.MeetingsTarget
public import TetrominoDeposition.Sh.CutMass.Site.Splice
public import TetrominoDeposition.Sh.CutMass.Site.Band
public import TetrominoDeposition.Sh.Anchor.Insert
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Costs

open Graphical Shells Anchor
open Shells.Variables (Scales)
open Sh.SlabCost (cost)

variable {n : Counts} {A : Sources} {T : Time} {H : ℝ} {p q : History} {a b : Layer}

lemma compare (hn : good n) (hp : Near T A H n p)
    (hq : path n (pre T) (post 0) q) (he : q.start = p.start) :
    pay q ≤ pay p + H := by
  obtain ⟨_,⟨i,hi,rfl⟩,_,hh⟩ := hp.2
  have hb : A.offer i + pay q ≤ Vacancy.maximum n T A :=
    (Site.maximum_eq hn A T).2 ⟨q,hq,i,he.trans hi,rfl⟩
  linarith only [hb,hh]

lemma suffix (hn : good n) (hp : Near T A H n p) (ha : p.On none a)
    (hq : path n a (post 0) q) (he : q.start = p.site a) :
    pay q ≤ pay (p.restrict a (post 0)) + H := by
  have hi : a ∈ Icc (pre T) (post 0) := by rw [← hp.1.2.1,← hp.1.2.2]; exact ha.2
  obtain ⟨hl,_,hf,hs,_⟩ := cut_path hp.1 ha.1 hi
  have hf' := compare hn hp (glue hl hq (hf.trans he.symm)).1 hs
  rw [pay_join,pay_split hp.1 ha] at hf'
  linarith only [hf']

lemma middle (hn : good n) (hp : Near T A H n p) (ha : p.On none a) (hb : p.On none b)
    (hab : a ≤ b) (v : ℝ) (hq : Endpoints (axis n) none a b (p.site a) (p.site b) q) :
    cost v (p.restrict a b) ≤ cost v q + H := by
  have hi : b ∈ Icc (pre T) (post 0) := by rw [← hp.1.2.1,← hp.1.2.2]; exact hb.2
  have hj : pre T ≤ a := hp.1.2.1.symm.trans_le ha.2.1
  obtain ⟨hl,_,hf,hs,_⟩ := cut_path hp.1 ha.1 ⟨hj,hab.trans hi.2⟩
  have hr := (cut_path hp.1 hb.1 hi).2.1
  have h₁ := glue (q := q) hl hq.1 (hf.trans hq.2.1.symm)
  have h₂ := glue h₁.1 hr (h₁.2.1.trans hq.2.2)
  have h := compare hn hp h₂.1 hs
  rw [pay_join,pay_join,Site.split_three hp.1 ha.1 hb.1 hj hab hi.2] at h
  unfold SlabCost.cost History.duration
  rw [hq.1.2.1,hq.1.2.2]
  change v*(time b-time a) - pay (p.restrict a b) ≤ v*(time b-time a) - pay q + H
  linarith only [h]

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Costs
