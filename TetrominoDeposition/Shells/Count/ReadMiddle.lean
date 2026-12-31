/-
Le Chen. Simultaneous links at all real times and both layers of every launch. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.ReadLink
public import TetrominoDeposition.Shells.Count.ReadReward
public import TetrominoDeposition.Shells.Count.ReadLinkPad

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)
open Diameter (Script readHistory readSet readSet_meas readHistory_iff readHistory_valid)
open Graphical (test_exists test_forall test_const test_imp)

open Free (cuts cuts_countable)

def middleSet (v N r B W C : ℝ) (z : Centre) (k : Script) : Set AxisZ :=
  let a := before (z.1-2*r)
  let b := after (z.1+2*r)
  {X | ((fullPath N k X).restrict a b).centered v ≤ C*B ∧
    ∀ t : cuts z.1 r, ∀ i ∈ siteWindow z.2 (4*W),
      X ∈ linkSet v B W C z.2 a (before t) (atCut N k a) (fun _ => i) ∧
      X ∈ linkSet v B W C z.2 (after t) b (fun _ => i) (atCut N k b)}

lemma middleSet_meas (v N r B W C : ℝ) (z : Centre) (k : Script) :
    MeasurableSet (middleSet v N r B W C z k) := by
  have : Countable (cuts z.1 r) := (cuts_countable z.1 r).to_subtype
  let a := before (z.1-2*r)
  let b := after (z.1+2*r)
  refine (measurableSet_le (middleScore_meas v N k a b) measurable_const).inter
    (test_forall fun t : cuts z.1 r => test_forall fun i : ℤ =>
      test_imp (test_const (i ∈ siteWindow z.2 (4*W))) ?_)
  exact (linkSet_meas _ _ _ _ _ a (before t) (atCut_meas N k a) measurable_const).inter
    (linkSet_meas _ _ _ _ _ (after t) b measurable_const (atCut_meas N k b))

lemma middleSet_iff {X : AxisZ} (hx : RegularAxis X) (hc : Cutting X)
    (v N r B W C : ℝ) (z : Centre) (k : Script) :
    X ∈ middleSet v N r B W C z k ↔ Middle v r B W C z X (fullPath N k X) := by
  refine and_congr_right fun _ => ?_
  constructor
  · intro h c hl i hi
    refine ⟨link_to hx hc hl hi.1 ?_,link_from hx hc hl hi.1 ?_⟩
    · intro t ht
      exact (linkSet_iff hx).mp (h ⟨t,ht⟩ i hi.2).1
    · intro t ht
      exact (linkSet_iff hx).mp (h ⟨t,ht⟩ i hi.2).2
  · intro h t i hi
    have ht := t.property.1
    exact ⟨(linkSet_iff hx).mpr (h (before t) (.inl rfl) i ⟨ht,hi⟩).1,
      (linkSet_iff hx).mpr (h (after t) (.inr (.inl rfl)) i ⟨ht,hi⟩).2⟩

end TetrominoDeposition.Shells.Count
