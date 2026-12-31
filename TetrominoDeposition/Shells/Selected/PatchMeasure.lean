/-
Le Chen. Integrate the association estimate over the unobserved clock exchange. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.PatchMeasureDef

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Shells.Selected

open Cell (RecordZ AxisZ)
open scoped ENNReal

lemma patch_fubini {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {M : Measure S} {P : Measure T} [IsProbabilityMeasure P] {A B : Set (S × T)}
    (ha : MeasurableSet A) (hb : MeasurableSet B) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ∀ᵐ x ∂M, P.real (Prod.mk x ⁻¹' A) ≤ P.real (Prod.mk x ⁻¹' B) * c.toReal) :
    M.prod P A ≤ M.prod P B * c := by
  rw [Measure.prod_apply ha,Measure.prod_apply hb,← lintegral_mul_const' _ _ hc]
  apply lintegral_mono_ae
  filter_upwards [h] with x hx
  apply (ENNReal.toReal_le_toReal (measure_ne_top P _)
    (ENNReal.mul_ne_top (measure_ne_top P _) hc)).mp
  rw [ENNReal.toReal_mul]
  exact hx

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {g : Ω → RecordZ} {τ : RecordZ × RecordZ → RecordZ × RecordZ} {B E : Set AxisZ}

lemma changed_bound (hg : Measurable g)
    (hτ : MeasurePreserving τ ((P.map g).prod (P.map g)) ((P.map g).prod (P.map g)))
    (ht : Involutive τ) (hB : MeasurableSet B) (hE : MeasurableSet E)
    (h : ∀ᵐ w ∂P.prod P,
      P.real {ω | ((τ (g w.1,g ω)).1,g w.2) ∈ B ∧ (g ω,g w.2) ∈ E} ≤
        P.real {ω | ((τ (g w.1,g ω)).1,g w.2) ∈ B} * ((P.map g).prod (P.map g)).real E) :
    (((P.map g).prod (P.map g)).prod (P.map g)) (Changed τ B E) ≤
      (P.map g).prod (P.map g) B * (P.map g).prod (P.map g) E := by
  let Q := P.map g
  let μ := Q.prod Q
  have hq : MeasurePreserving g P Q := ⟨hg,rfl⟩
  have : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  let G := Prod.map (Prod.map g g) g
  let F := patchChange τ ∘ G
  have hf : MeasurePreserving F ((P.prod P).prod P) (μ.prod Q) :=
    (patchChange_law hτ).comp ((hq.prod hq).prod hq)
  have hb : MeasurePreserving (Prod.fst ∘ F) ((P.prod P).prod P) μ :=
    measurePreserving_fst.comp hf
  have hc := changed_meas hτ.measurable hB hE
  rw [← hf.measure_preimage hc.nullMeasurableSet,← hb.measure_preimage hB.nullMeasurableSet]
  refine patch_fubini (hf.measurable hc) (hb.measurable hB) (measure_ne_top μ E) ?_
  filter_upwards [h] with w hw
  have he : Prod.mk w ⁻¹' (F ⁻¹' Changed τ B E) =
      {ω | ((τ (g w.1,g ω)).1,g w.2) ∈ B ∧ (g ω,g w.2) ∈ E} := by
    ext ω
    exact patchChange_iff ht (G (w,ω))
  rw [he]
  exact hw

end TetrominoDeposition.Shells.Selected
