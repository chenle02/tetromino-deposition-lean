/- Le Chen. I12b sharp. Transfer an arbitrary encounter without rounding its time or its layer. -/
module

public import TetrominoDeposition.Sh.UprightCutCount.Move
public import TetrominoDeposition.Sh.UprightEarly.Core

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Cuts.B2

open Shells Shells.Count
open Exchange Exchange.Moments
open Graphical (Clocks Counts Time)
open Cell (AxisZ)
open Anchor (axis pre post Span layer)
open Shells.Variables (Scales)

universe u

variable {d : Data} {n : Counts} {u : Cell.RecordZ} {X : AxisZ}
  {i x : ℤ} {β : ℝ} {p q : History} {c : Layer}

lemma prefixes (hp : Anchor.path n (pre d.H) (pre 0) p)
    (hq : Anchor.path n (pre d.H) (pre 0) q)
    (hc : IsLayer none c) (ht : (i:ℝ) ≤ time c + d.H)
    (hi : c ∈ Icc (pre d.H) (pre 0))
    (ha : (p.restrict (pre d.H) c).Apart (q.restrict (pre d.H) c) none) :
    Count.Early ((i:ℝ)-1) (moved d.H p) (moved d.H q) := by
  rintro e he ⟨o₁,o₂,h⟩
  obtain ⟨e₁,h₁,rfl⟩ := carry_of_on o₁
  obtain ⟨e₂,_,heq⟩ := carry_of_on o₂
  obtain rfl := moveLayer_inj.mp heq
  unfold moved at h
  rw [carry_site,carry_site,sub_zero,sub_zero] at h
  have hmid : e₂ ∈ Icc (pre d.H) c := by
    refine ⟨hp.2.1.symm.le.trans h₁.2.1,Prod.Lex.le_iff.mpr (.inl ?_)⟩
    change time e₂ + d.H ≤ (i:ℝ)-1 at he
    change time e₂ < time c
    linarith
  have lift (s : History) (hs : Anchor.path n (pre d.H) (pre 0) s) :=
    (CuttingPlanarity.cutting (axis n)).1 s none hs.1 (pre d.H) c (.inl rfl) hc
      ⟨hs.2.1.le,hi.1,hi.2.trans hs.2.2.symm.le⟩
  refine ha e₂ ⟨⟨h₁.1,hmid⟩,⟨h₁.1,hmid⟩,?_⟩
  rw [(lift p hp).2 _ hmid,(lift q hq).2 _ hmid]
  exact h

lemma hit_of_pair (hX : Rel (d.H:ℝ) 0 (Exchange.Early.axis u n full) X)
    (hi : (i,x) ∈ d.pairs β n) :
    Hit d.H β β i x (lists d.list) X := by
  obtain ⟨t,ht,ht',e,p,q,hp,hq,hx,hy,ha⟩ := hi
  obtain ⟨hc,hc'⟩ := onLayer (d := d) ht' e
  have he : time (atLayer d t e) + d.H = t := by
    have h' : -((d.H - t.toNNReal : Time) : ℝ) + d.H = t := by
      rw [NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.mpr ht'.2.le),
        Real.coe_toNNReal _ ht'.1.le]
      ring
    cases e <;> exact h'
  have ht'' : time (atLayer d t e) + d.H ∈ Ico (i:ℝ) (i+1) := by rw [he]; exact ht
  refine ⟨fun j => moved d.H (bif j then q else p),
    prefixes hp.1 hq.1 hc ht''.1 hc' ha,?_⟩
  rintro (_ | _)
  · refine ⟨moved_near (l := d.list) hX hp,moved_visit hp.1 hc ht'' hc' ?_⟩
    change |(p.site (layer (d.H - t.toNNReal,e)):ℝ) - x| ≤ β
    rw [hx,sub_self,abs_zero]
    exact (abs_nonneg _).trans hy
  · exact ⟨moved_near (l := single d.list) hX hq,moved_visit hq.1 hc ht'' hc' hy⟩

end TetrominoDeposition.Sh.Upright.Cuts.B2
