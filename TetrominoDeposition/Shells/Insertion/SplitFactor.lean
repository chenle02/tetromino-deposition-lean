/-
Le Chen. S6 insertion. Factor the weights of finite cylinders by replacement. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Insertion.SplitRectangle

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag RecordZ)
open Graphical (Time)

namespace Split

variable {K : Type} [Fintype K] {R : AxisZ → AxisZ} {C : K → AxisZ → Code}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure AxisZ} {f : Ω → AxisZ}

def Resample (P : Measure Ω) (μ : Measure AxisZ) (f : Ω → AxisZ) (R : AxisZ → AxisZ)
    (C : K → AxisZ → Code) : Prop :=
  ∀ i : K, ∃ g : Ω × Ω → AxisZ, MeasurePreserving g (P.prod P) μ ∧
    ∀ᵐ w ∂P.prod P, Replaces R C i (f w.1) (f w.2) (g w)

lemma rect_mass (hf : MeasurePreserving f P μ) (hr : Measurable R)
    (hc : ∀ i, Measurable (C i)) (hh : Resample P μ f R C)
    {A : Set AxisZ} {S : K → Set Code} (ha : MeasurableSet A)
    (hs : ∀ i, MeasurableSet (S i)) (L : Finset K) :
    μ (rect R C A S L) = μ (R ⁻¹' A) * ∏ i ∈ L, μ (C i ⁻¹' S i) := by
  classical
  induction L using Finset.induction_on with
  | empty =>
    have he : rect R C A S ∅ = R ⁻¹' A := by ext; simp [rect]
    rw [he,Finset.prod_empty,mul_one]
  | @insert i L hi ih =>
    obtain ⟨g,hg,hg'⟩ := hh i
    have he : g ⁻¹' rect R C A S (insert i L) =ᵐ[P.prod P]
        (f ⁻¹' rect R C A S L) ×ˢ (f ⁻¹' (C i ⁻¹' S i)) := by
      filter_upwards [hg'] with w hw
      exact rect_replace hi hw A S
    rw [← hg.measure_preimage (rect_meas hr hc ha hs (insert i L)).nullMeasurableSet,
      measure_congr he,Measure.prod_prod,
      hf.measure_preimage (rect_meas hr hc ha hs L).nullMeasurableSet,
      hf.measure_preimage (hc i (hs i)).nullMeasurableSet,ih,Finset.prod_insert hi,
      mul_assoc,mul_comm _ (μ (C i ⁻¹' S i))]

end Split

end TetrominoDeposition.Shells.Insertion
