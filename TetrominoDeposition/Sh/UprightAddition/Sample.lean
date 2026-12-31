/-
Le Chen. T:sh-order, I11c. The actual pair and a shifted one-sided clock on that same pair.
Book, Chapter 20. Adapts Sh.UprightMeet.SlabSample.
-/
module

public import TetrominoDeposition.Sh.UprightAddition.Supply
public import TetrominoDeposition.Sh.UprightMeet.SlabSample

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Addition

open Shells
open Cell (AxisZ)
open Shells.Variables (Scales)
open Shells.Common (Segment)

open Graphical Trace.Meet

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

abbrev halfLaw (P : Measure Ω) (N : Ω → Counts) :=
  P.map (Cell.stored N (fun _ => full))

abbrev pairLaw (P : Measure Ω) (N : Ω → Counts) := (halfLaw P N).prod (halfLaw P N)

def model (h : Clocks P N) : A3.Model (Ω × Ω) where
  P := P.prod P
  prob := inferInstance
  f := sample N
  μ := pairLaw P N
  probμ := by
    have : IsProbabilityMeasure (halfLaw P N) := axis_prob h
    exact inferInstanceAs (IsProbabilityMeasure ((halfLaw P N).prod (halfLaw P N)))
  pres := ⟨(axis_meas h).prodMap (axis_meas h),(axis_law h).symm⟩
  reg := axis_support h
  quiet := Interior.quiet_line (edge_clocks h)

lemma ring_read (X : AxisZ) (t : Time) (i : ℤ) :
    ring (rightHalf X) i t ↔ Launch X (-(t:ℝ)) (i,true) := by
  have ht : -(t:ℝ) ≤ 0 := neg_nonpos.mpr t.coe_nonneg
  simp only [Launch,ite_eq_right ht.not_gt,abs_neg,abs_of_nonneg t.coe_nonneg,
    Real.toNNReal_coe]
  rfl

/-- The shift drops a ring exactly at its new origin on arbitrary regular
input. At any fixed origin, the sampled pair is quiet there almost surely. -/
lemma read_clock (hp : UprightPaths.{u}) (h : Clocks P N) (T : ℝ) :
    ∃ C : AxisZ → Counts, Measurable C ∧
      (∀ X, RegularAxis X → regular (C X)) ∧
      (∀ X, RegularAxis X → ∀ i (t : Time),
        ring (C X) i t ↔ -(t:ℝ) ≠ 0 ∧ Launch X (-(t:ℝ)+T) (i,true)) ∧
      Clocks (P.prod P) (C ∘ sample N) ∧
      ∀ᵐ w ∂P.prod P, good (C (sample N w)) ∧
        ∀ t ≤ T, ∀ z, Launch (sample N w) t z ↔
          Launch (Anchor.axis (C (sample N w))) (t + -T) z := by
  obtain ⟨L,_,hr,hl⟩ := axisShift.{u}
  obtain ⟨hc,he⟩ := hl 1 Ω P N (fun _ => full) (edge_clocks h) T 0
  let C := rightHalf ∘ L T 0
  have hm : Clocks (P.prod P) (C ∘ sample N) :=
    reflect_clocks h (L T 0) (fun X hX => (hr T 0 X hX).1) hc
  refine ⟨C,rightHalf_meas.comp hc.measurable,
    fun X hX => rightHalf_reg (hr T 0 X hX).1,?_,hm,?_⟩
  · intro X hX i t
    change ring (rightHalf (L T 0 X)) i t ↔ _
    rw [ring_read,(hr T 0 X hX).2,add_zero]
  filter_upwards [(hp.search.2 _ _ _ hm).1,he,
    (measurePreserving_fst (μ := P) (ν := P)).quasiMeasurePreserving.ae (regular_ae h),
    (measurePreserving_snd (μ := P) (ν := P)).quasiMeasurePreserving.ae (regular_ae h)]
      with w hw hw' h₁ h₂
  refine ⟨hw.1,?_⟩
  rintro t ht ⟨i,e⟩
  have hz : t + -T ≤ 0 := by simpa [sub_eq_add_neg] using sub_nonpos.mpr ht
  cases e
  · have hA := no_false _ h₁ _ h₂ t i
    have hB : ¬ Launch (Anchor.axis (C (sample N w))) (t + -T) (i,false) := by
      simp only [Launch,ite_eq_right hz.not_gt,Anchor.axis,Cell.storeField,Cell.fieldOf,
        Int.toNat_natCast]
      exact fun hj => Bool.noConfusion ((Cell.stream_ring hw.1.1 full false).mp hj).2
    exact iff_of_false hA hB
  · have hh := hw' (t + -T) i true
    rw [add_assoc,neg_add_cancel,add_zero,add_zero] at hh
    exact hh.symm.trans (axis_channel _ _ hz i)

end TetrominoDeposition.Sh.Upright.Addition
