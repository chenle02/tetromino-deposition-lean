/-
Le Chen. IV.3. Translate the entire preceding half-line. Adapts
Sh/UprightMeet/SlabSample, removing the lower time cutoff.
-/
module

public import TetrominoDeposition.Sh.UprightDiameter.PartsTarget
public import TetrominoDeposition.Sh.UprightMeet.SlabSample

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Priced

open Graphical Shells
open Trace.Meet (rightHalf reflect_clocks edge_clocks no_false axis_channel)

universe u

theorem transport : Transport.{u} := by
  intro hp Ω _ P _ N h T
  obtain ⟨C,_,hr,hl⟩ := axisShift.{u}
  obtain ⟨hc,he⟩ := hl 1 Ω P N (fun _ => full) (edge_clocks h) T 0
  let M := rightHalf ∘ C T 0 ∘ sample N
  have hm : Clocks (P.prod P) M := reflect_clocks h (C T 0) (fun X hX => (hr T 0 X hX).1) hc
  refine ⟨M,hm,?_⟩
  filter_upwards [(hp.search.2 _ _ M hm).1,he,
    (measurePreserving_fst (μ := P) (ν := P)).quasiMeasurePreserving.ae (regular_ae h),
    (measurePreserving_snd (μ := P) (ν := P)).quasiMeasurePreserving.ae (regular_ae h)] with w hw hw' h₁ h₂
  refine ⟨hw.1,?_⟩
  rintro t ht ⟨i,e⟩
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

end TetrominoDeposition.Sh.Upright.Priced
