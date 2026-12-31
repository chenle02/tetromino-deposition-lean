/-
Le Chen. T:sh-order, I13e–g. D1. A closed slab contains only true arrivals. Book, Chapter
20.
-/
module

public import TetrominoDeposition.Sh.UprightCrossings.ClockSupply
public import TetrominoDeposition.Sh.UprightAddition.Sample
public import TetrominoDeposition.Shells.Diameter.ReadLaunch
public import TetrominoDeposition.Graphical.Selection
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped Classical NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Crossing

open Shells
open Cell (AxisZ Tag)
open Shells.Variables (Scales)
open Shells.Diameter (Region)
open Shells.Lines (Clock Datum Adds Agree Change Coupled Allowed)

open Graphical Addition Trace.Meet

namespace Slab

def colours (a b : ℝ) : Set AxisZ :=
  {X | ∀ j : Diameter.Occurrence, j.active X → j.stamp X ∈ Icc a b → j.tag.2 = true}

lemma colours_meas (a b : ℝ) : MeasurableSet (colours a b) :=
  test_forall fun j => test_imp j.active_meas
    (test_imp (measurableSet_Icc.preimage j.stamp_meas) (test_const _))

variable {a b : ℝ} {X Y : AxisZ} {n : Counts}

lemma colours_iff (hx : RegularAxis X) : X ∈ colours a b ↔ Marked a b X := by
  constructor
  · intro h t ht z hz
    obtain ⟨j,hj,rfl,rfl⟩ := Diameter.occurrence_of_launch hx hz
    exact h j hj ht
  · intro h j hj ht
    exact h _ ht _ (j.launch hx hj)

lemma colours_local (a b : ℝ) : (Region.mk a b univ).Local (fun X => X ∈ colours a b) := by
  intro X Y hx hy he
  apply propext
  change X ∈ colours a b ↔ Y ∈ colours a b
  rw [colours_iff hx,colours_iff hy]
  exact ⟨fun h t ht z hz => h t ht z ((he t ht z trivial).mpr hz),
    fun h t ht z hz => h t ht z ((he t ht z trivial).mp hz)⟩

lemma colours_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (h : Clocks P N) (a b : ℝ) :
    ∀ᵐ w ∂P.prod P, sample N w ∈ colours a b := by
  filter_upwards [axis_support h,(Measure.quasiMeasurePreserving_fst (ν := P)).ae (regular_ae h),
    (Measure.quasiMeasurePreserving_snd (μ := P)).ae (regular_ae h)] with w hw h₁ h₂
  apply (colours_iff hw.1).mpr
  rintro t _ ⟨i,(_|_)⟩ ht
  · exact (no_false _ h₁ _ h₂ t i ht).elim
  · rfl

lemma match_launch (hn : regular n)
    (hr : ∀ i (s : Time), ring n i s ↔ -(s:ℝ) ≠ 0 ∧ Launch X (-(s:ℝ)+b) (i,true))
    (hc : Marked a b X) (hq : ∀ z, ¬ Launch X b z) :
    ∀ t, a ≤ t → t ≤ b → ∀ z,
      Launch X t z ↔ Launch (Anchor.axis n) (t + -b) z := by
  rintro t hl ht ⟨i,(_|_)⟩
  · refine iff_of_false (fun h => Bool.noConfusion (hc _ ⟨hl,ht⟩ _ h)) ?_
    have hz : t + -b ≤ 0 := by simpa [sub_eq_add_neg] using sub_nonpos.mpr ht
    simp only [Launch,ite_eq_right hz.not_gt,Anchor.axis,Cell.storeField,Cell.fieldOf,
      Int.toNat_natCast]
    exact fun hj => Bool.noConfusion ((Cell.stream_ring hn full false).mp hj).2
  · let s : Time := ⟨b-t,sub_nonneg.mpr ht⟩
    have he : t + -b = -(s:ℝ) := by change t + -b = -(b-t); ring
    have he' : -(s:ℝ)+b = t := by change -(b-t)+b = t; ring
    have hread : rightHalf (Anchor.axis n) = n := rightHalf_eq _ _
    rw [he,← ring_read,hread,hr i s,he']
    refine ⟨fun h => ⟨?_,h⟩,And.right⟩
    intro hz
    rw [hz,zero_add] at he'
    exact hq _ (he'.symm ▸ h)

end Slab

end TetrominoDeposition.Sh.Upright.Crossing
