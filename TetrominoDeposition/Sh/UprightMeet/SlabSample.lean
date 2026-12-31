/-
Le Chen. T:sh-order, I10i, P:sh-bar-count V.2 and V.4. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightMeet.Reflect
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Trace.Meet

open Graphical Shells Shells.Variables

universe u

def Matches (T : ℝ) (X : Cell.AxisZ) (n : Counts) : Prop :=
  ∀ t, 0 ≤ t → t ≤ T → ∀ z, Launch X t z ↔ Launch (Anchor.axis n) (t + -T) z

lemma no_false (n : Counts) (hn : regular n) (m : Counts) (hm : regular m)
    (t : ℝ) (i : ℤ) :
    ¬ Launch (LineInput.pair n m full full) t (i,false) := by
  unfold Launch
  split <;> simp only [Cell.storeField,Cell.fieldOf,Int.toNat_natCast]
  · exact fun h => Bool.noConfusion ((Cell.stream_ring hn full false).mp h).2
  · exact fun h => Bool.noConfusion ((Cell.stream_ring hm full false).mp h).2

lemma axis_channel (Y : Cell.AxisZ) (t : ℝ) (ht : t ≤ 0) (i : ℤ) :
    Launch Y t (i,true) ↔ Launch (Anchor.axis (rightHalf Y)) t (i,true) := by
  simp only [Launch,ite_eq_right ht.not_gt,Anchor.axis,Cell.storeField,Cell.fieldOf,
    Int.toNat_natCast,all_tags]
  rfl

lemma slab_sample (hp : UprightPaths.{u}) (T : ℝ)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (h : Clocks P N) :
    ∃ M : Ω × Ω → Counts, Clocks (P.prod P) M ∧
      ∀ᵐ w ∂P.prod P, good (M w) ∧ Matches T (sample N w) (M w) := by
  obtain ⟨C,_,hr,hl⟩ := axisShift.{u}
  obtain ⟨hc,he⟩ := hl 1 Ω P N (fun _ => full) (edge_clocks h) T 0
  let M := rightHalf ∘ C T 0 ∘ sample N
  have hm : Clocks (P.prod P) M := reflect_clocks h (C T 0) (fun X hX => (hr T 0 X hX).1) hc
  refine ⟨M,hm,?_⟩
  filter_upwards [(hp.search.2 _ _ M hm).1,he,
    (measurePreserving_fst (μ := P) (ν := P)).quasiMeasurePreserving.ae (regular_ae h),
    (measurePreserving_snd (μ := P) (ν := P)).quasiMeasurePreserving.ae (regular_ae h)] with w hw hw' h₁ h₂
  refine ⟨hw.1,?_⟩
  rintro t _ ht ⟨i,e⟩
  have hz : t + -T ≤ 0 := by simpa [sub_eq_add_neg] using sub_nonpos.mpr ht
  cases e
  · have hA := no_false _ h₁ _ h₂ t i
    have hB : ¬ Launch (Anchor.axis (M w)) (t + -T) (i,false) := by
      simp only [Launch,ite_eq_right hz.not_gt,Anchor.axis,Cell.storeField,Cell.fieldOf,Int.toNat_natCast]
      exact fun hj => Bool.noConfusion ((Cell.stream_ring hw.1.1 full false).mp hj).2
    exact iff_of_false hA hB
  · have hh := hw' (t + -T) i true
    rw [add_assoc,neg_add_cancel,add_zero,add_zero] at hh
    exact hh.symm.trans (axis_channel _ _ hz i)

end TetrominoDeposition.Sh.Upright.Trace.Meet
