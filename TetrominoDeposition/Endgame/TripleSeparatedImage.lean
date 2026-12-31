/-
Le Chen. Transfer the independence of the two pairs to the physical image. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TripleSeparatedSplit
public import TetrominoDeposition.Endgame.TripleFarLaws

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace TetrominoDeposition.Endgame.Triple.Separation

open Graphical

/-- No lower bound on the age or radius. In particular, for the restarted
reader this gives the actual image law even before the asymptotic tail. -/
lemma sample_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {data : LocalData Ω} {α : unitInterval} {a : Ω → Offers.Row}
    (hc : MarkedClocks α P data.N data.A) (ν : Gaussian.Law) [IsProbabilityMeasure ν]
    (ha : AEMeasurable a P) (n r : ℕ) :
    HasLaw (localFar data a n r) ((P.prod ν).map (localFar data a n r)) (P.prod ν) := by
  have h : AEMeasurable (localMiddle data a n) (P.prod ν) :=
    (ha.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
      (measurable_snd.prodMk ((Measurable.of_eval fun i => gain_meas hc n i).prodMk
        (gain_meas hc (2 * (n : Time)) 0))).aemeasurable
  have he := (measurable_readEnds r).comp_aemeasurable h
  have hl (s : Time) (y : ℤ) :
      AEMeasurable (data.loss .path s y (r / 8 : ℕ)) (P.prod ν) :=
    loss_meas hc .path s y (Nat.cast_nonneg (r / 8))
  let code : CutGain → ℕ
    | .zero => 0
    | .two => 1
    | .plus => 2
    | .minus => 3
  have hi : Function.Injective code := by
    intro i j
    cases i <;> cases j <;> simp [code]
  have : Countable CutGain := hi.countable
  have hp : AEMeasurable (pathLoss data n r) (P.prod ν) := by
    apply AEMeasurable.of_eval
    intro i
    cases i
    · exact hl n 0
    · exact hl (2 * (n : Time)) 0
    · exact hl n r
    · exact hl n (-(r : ℤ))
  exact ⟨he.fst.prodMk (he.snd.prodMk hp), rfl⟩

lemma on_image {S A B : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace B]
    {P : Measure S} {Λ : Measure FarSample} {f : S → FarSample}
    {u : FarSample → A} {v : FarSample → B} (hf : HasLaw f Λ P)
    (hu : Measurable u) (hv : Measurable v) (hi : IndepFun (u ∘ f) (v ∘ f) P) :
    IndepFun u v Λ := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro a b ha hb
  rw [← hf.map_eq, Measure.map_apply_of_aemeasurable hf.aemeasurable ((hu ha).inter (hv hb)),
    Measure.map_apply_of_aemeasurable hf.aemeasurable (hu ha),
    Measure.map_apply_of_aemeasurable hf.aemeasurable (hv hb)]
  exact hi.measure_inter_preimage_eq_mul a b ha hb

lemma image_pairs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {data : LocalData Ω} {α : unitInterval} {ν : Gaussian.Law} [IsProbabilityMeasure ν]
    {D : ℝ≥0} {n r : ℕ} {a : Ω → Offers.Row} {Λ : Measure FarSample}
    (hc : MarkedClocks α P data.N data.A) (hw : Gaussian.Walk ν D)
    (hr : 2 ≤ r) (hf : HasLaw (localFar data a n r) Λ (P.prod ν)) :
    IndepFun (fun s : FarSample => (outer s, cutJ s)) cutG Λ ∧
    IndepFun (fun s : FarSample => (s.2.1, cutG s)) cutJ Λ := by
  have ho : Measurable outer :=
    (((measurable_pi_apply Middle.walkPlus).comp measurable_fst).sub
      ((measurable_pi_apply Middle.walkMinus).comp measurable_fst)).sub measurable_snd.fst
  have h : IndepFun (fun s : FarSample => (s.2.1, cutG s))
      (fun s => (outer s, cutJ s)) Λ :=
    on_image hf (measurable_snd.fst.prodMk Far.measurable_cutG)
      (ho.prodMk Far.measurable_cutJ) (split_pairs hc hw hr a n)
  exact ⟨h.symm.comp measurable_id measurable_snd, h.comp measurable_id measurable_snd⟩

end TetrominoDeposition.Endgame.Triple.Separation
