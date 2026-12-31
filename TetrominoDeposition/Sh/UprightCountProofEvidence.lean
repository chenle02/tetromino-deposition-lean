/-
Le Chen. T:sh-order, I11d. P:sh-bar-count, A4. The middle cuts and the two measurable
encounter certificates. Adapted from Shells.Count.{ReadMiddle,ReadEvidence}. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightCountProofReadAfter
public import TetrominoDeposition.Sh.UprightCountProofReadLink
public import TetrominoDeposition.Sh.UprightCountProofPad

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Sh.Upright.Counting

open Shells
open Cell (AxisZ Tag)
open Shells.Count (Face Rewards whole Narrow Early InBox Centre Packed Exterior Tests
  MeasurableFace MeasurableRewards tally Moment)

open Shells.Count (fullPath atCut atCut_meas narrowSet narrowSet_meas narrowSet_iff)

open Diameter (Script readHistory readSet readSet_meas readHistory_iff readHistory_valid)
open Graphical (test_exists test_forall test_const test_imp)

open Free (cuts cuts_countable)

def middleSet (v N r B W C : ℝ) (z : Centre) (k : Script) : Set AxisZ :=
  let a := before (z.1-2*r)
  let b := after (z.1+2*r)
  {X | centred v ((fullPath N k X).restrict a b) ≤ C*B ∧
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

variable {Y : Type*} [MeasurableSpace Y] {b : AxisZ × Y → Rewards}

lemma reads_evidence (hb : MeasurableRewards b) (hc : ∀ X, RegularAxis X → Cutting X)
    (v N r B W C : ℝ) :
    ∃ E, ReadsEvidence v N r B W C b E := by
  let A (z : Centre) (i : Script) := narrowSet N r W C z i ∩ middleSet v N r B W C z i
  refine ⟨fun z => pairSet N (z.1-2*r) (C*B) b (A z),fun z => ⟨?_,?_⟩⟩
  · exact pairSet_meas hb _ _ _ fun i =>
      (narrowSet_meas N r W C z i).inter (middleSet_meas v N r B W C z i)
  intro w hx
  exact pairSet_iff (P := fun X p => Narrow r W C z p ∧ Middle v r B W C z X p) hx
    (fun i hi => and_congr (narrowSet_iff hx hi) (middleSet_iff hx (hc _ hx) v N r B W C z i))

end TetrominoDeposition.Sh.Upright.Counting
