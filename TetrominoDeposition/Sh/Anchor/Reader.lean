/- Le Chen. A jointly measurable observation of an extreme path. -/
module

public import TetrominoDeposition.Sh.Anchor.Probes

@[expose] public section
noncomputable section

open MeasureTheory Set Function
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Anchor
open Graphical Shells CuttingPlanarity

variable {n m : Counts} {a b c : Layer} {p q : History}

open Diameter
namespace Probe

abbrev Entry (A : Sources) := Fin A.size × Script
variable {A : Sources} {z : Input} {i : Entry A}

def allowed (A : Sources) (z : Input) (i : Entry A) :=
  valid z i.2 ∧ i.2.1 = A.site i.1

def value (A : Sources) (i : Entry A) : ℝ := A.offer i.1 + i.2.2.length

def highest (A : Sources) (z : Input) (i : Entry A) :=
  allowed A z i ∧ ∀ j, allowed A z j → value A j ≤ value A i

def occupies (A : Sources) (z : Input) (x : ℤ) :=
  ∃ i, highest A z i ∧ (hist z i.2).site (atCut z) = x

def sign (r : Bool) (x y : ℤ) := if r then y ≤ x else x ≤ y

def outer (A : Sources) (r : Bool) (z : Input) (x : ℤ) :=
  occupies A z x ∧ ∀ y, occupies A z y → sign r x y

lemma outer_meas (A : Sources) (r : Bool) (x : ℤ) :
    MeasurableSet {z | outer A r z x} := by
  have ha (i : Entry A) : MeasurableSet {z | allowed A z i} :=
    (valid_meas i.2).inter (test_const _)
  have hh (i : Entry A) : MeasurableSet {z | highest A z i} :=
    (ha i).inter (test_forall fun j => test_imp (ha j) (test_const (value A j ≤ value A i)))
  have ho (y : ℤ) : MeasurableSet {z | occupies A z y} :=
    test_exists fun i => (hh i).inter
      (measurableSet_eq_fun (site_meas i.2 co_meas) measurable_const)
  exact (ho x).inter (test_forall fun y => test_imp (ho y) (test_const (sign r x y)))

lemma sound (hn : good z.1) (h : allowed A z i) :
    path z.1 (lo z) (hi z) (hist z i.2) ∧ fromList A (hist z i.2) (value A i) := by
  refine ⟨readHistory_valid (axis_regular hn.1) h.1,i.1,h.2,?_⟩
  simp [value,pay,hist,readHistory]

lemma complete (hn : good z.1) {v : ℝ} (hp : path z.1 (lo z) (hi z) p)
    (hf : fromList A p v) : ∃ i, allowed A z i ∧ hist z i.2 = p ∧ value A i = v := by
  obtain ⟨j,hj,hv⟩ := hf
  obtain ⟨w,hw,eq⟩ := (readHistory_iff (axis_regular hn.1)).mp hp
  change hist z w = p at eq
  subst p
  exact ⟨(j,w),⟨hw,hj⟩,rfl,by simp [hv,value,pay,hist,readHistory]⟩

lemma realizes (hn : good z.1) (x : ℤ) : occupies A z x ↔
    ∃ p, path z.1 (lo z) (hi z) p ∧
      (∃ v, fromList A p v ∧ IsGreatest (totals z.1 A (lo z) (hi z)) v) ∧
      p.site (atCut z) = x := by
  constructor
  · rintro ⟨i,⟨ha,hh⟩,he⟩
    obtain ⟨hp,hf⟩ := sound hn ha
    refine ⟨_,hp,⟨_,hf,⟨_,hp,hf⟩,?_⟩,he⟩
    rintro v ⟨q,hq,hg⟩
    obtain ⟨j,hj,_,rfl⟩ := complete hn hq hg
    exact hh j hj
  · rintro ⟨q,hq,⟨v,hv,hm⟩,rfl⟩
    obtain ⟨i,hi,rfl,rfl⟩ := complete hn hq hv
    refine ⟨i,⟨hi,?_⟩,rfl⟩
    intro j hj
    exact hm.2 ⟨_,sound hn hj⟩

lemma unique_outer (hn : good z.1) {right : Bool} (he : extreme z.1 A (lo z) (hi z) right p)
    (hc : p.On none (atCut z)) : uniqueAt (outer A right z) (p.site (atCut z)) := by
  have hm : occupies A z (p.site (atCut z)) := (realizes hn _).mpr ⟨p,he.1.1,he.1.2,rfl⟩
  have hs : ∀ y, occupies A z y → sign right (p.site (atCut z)) y := by
    intro y hy
    obtain ⟨q,hq,hw,rfl⟩ := (realizes hn y).mp hy
    exact he.2 q ⟨hq,hw⟩ _ hc
  refine ⟨⟨hm,hs⟩,fun y hy => ?_⟩
  have h₁ := hs y hy.1
  have h₂ := hy.2 _ hm
  cases right
  · exact le_antisymm h₂ h₁
  · exact le_antisymm h₁ h₂

end Probe

theorem reader_of_extremes (ex : Extremes) : ExtremeReader := by
  intro A right
  refine ⟨fun z => Graphical.pick (Probe.outer A right z) id 0,
    measurable_pick (p := Probe.outer A right) (f := fun _ => id) (Probe.outer_meas A right)
      (fun _ => measurable_const) measurable_const,?_⟩
  intro n hn u v huv
  obtain ⟨p,hp⟩ := (ex n hn _ _ huv right A).1
  refine ⟨p,hp,?_⟩
  intro c hc
  exact pick_eq id 0 (Probe.unique_outer (z := (n,u,v,c)) hn hp hc)

end TetrominoDeposition.Sh.Anchor
