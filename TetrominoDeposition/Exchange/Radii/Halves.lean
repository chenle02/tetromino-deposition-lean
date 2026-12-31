/-
Le Chen. An almost sure property of the pairs of sampled half clocks holds for almost all
pairs of clocks, also if it is not measurable. The good set of H13 is such a property. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.Radii.Trust
import TetrominoDeposition.Exchange.OperationsLaws
import TetrominoDeposition.Cell.CrossPairs

@[expose] public section
noncomputable section

open MeasureTheory Function Set

namespace TetrominoDeposition.Exchange.Radii

open Shells Shells.Fresh
open Cell (AxisZ RecordZ Copies Horizon)
open Graphical (Counts)

/-- The two halves of V as the second halves of two clocks. -/
def split (w : Clock × Clock) : Clock × Clock :=
  (⟨(w.2.1.1, w.1.1.1), regular_iff.mpr ⟨(regular_iff.mp w.2.2).1, (regular_iff.mp w.1.2).1⟩⟩,
    ⟨(w.2.1.2, w.1.1.2), regular_iff.mpr ⟨(regular_iff.mp w.2.2).2, (regular_iff.mp w.1.2).2⟩⟩)

variable {α : unitInterval} {μ : Measure Clock} [IsProbabilityMeasure μ]
  {N : Clock → Counts} {B : Clock → Cell.Bits}

theorem split_law (Rd : Reads α μ N B) : MeasurePreserving split (μ.prod μ) (μ.prod μ) := by
  have hm : Measurable split := by
    have h1 : Measurable fun w : Clock × Clock => w.1.1 := measurable_subtypeVal.comp measurable_fst
    have h2 : Measurable fun w : Clock × Clock => w.2.1 := measurable_subtypeVal.comp measurable_snd
    exact ((h2.fst.prodMk h1.fst).subtype_mk).prodMk ((h2.snd.prodMk h1.snd).subtype_mk)
  let Q := μ.map (Cell.stored N B)
  have hQ : IsProbabilityMeasure Q :=
    ⟨by rw [Measure.map_apply (Cell.stored_meas Rd.clocks) MeasurableSet.univ, preimage_univ,
      measure_univ]⟩
  have hv : MeasurePreserving (Subtype.val : Clock → AxisZ) μ (Q.prod Q) :=
    ⟨measurable_subtypeVal, Rd.law⟩
  have hw : MeasurePreserving values (μ.prod μ) ((Q.prod Q).prod (Q.prod Q)) := hv.prod hv
  refine ⟨hm, Ops.law_ext ?_⟩
  rw [Measure.map_map hw.measurable hm, hw.map_eq]
  exact (((Cell.pair_rows Q).comp Measure.measurePreserving_swap).comp hw).map_eq

/-- The transfer, for any set. -/
theorem halves_ae (Rd : Reads α μ N B) {T : Set Copies}
    (h : ∀ᵐ w ∂(μ.prod μ).prod (μ.prod μ), Variables.sampled (Cell.stored N B) w ∈ T) :
    ∀ᵐ V ∂μ.prod μ, values V ∈ T := by
  have k := (split_law Rd).prod (split_law Rd)
  have key : MeasurePreserving (fun w : (Clock × Clock) × (Clock × Clock) =>
      (split (w.1.1, w.2.1), split (w.1.2, w.2.2)))
      ((μ.prod μ).prod (μ.prod μ)) ((μ.prod μ).prod (μ.prod μ)) := k.comp (Cell.pair_rows μ)
  have a0 : ∀ᵐ p : Clock × Clock ∂μ.prod μ, p.1.1.2 = Cell.stored N B p.1 ∧
      p.2.1.2 = Cell.stored N B p.2 :=
    (Measure.quasiMeasurePreserving_fst.ae Rd.half).and
      (Measure.quasiMeasurePreserving_snd.ae Rd.half)
  have a1 : ∀ᵐ w : (Clock × Clock) × (Clock × Clock) ∂(μ.prod μ).prod (μ.prod μ),
      w.1.1.1.2 = Cell.stored N B w.1.1 ∧ w.1.2.1.2 = Cell.stored N B w.1.2 :=
    Measure.quasiMeasurePreserving_fst.ae a0
  have a2 : ∀ᵐ w : (Clock × Clock) × (Clock × Clock) ∂(μ.prod μ).prod (μ.prod μ),
      w.2.1.1.2 = Cell.stored N B w.2.1 ∧ w.2.2.1.2 = Cell.stored N B w.2.2 :=
    Measure.quasiMeasurePreserving_snd.ae a0
  have h1 := key.quasiMeasurePreserving.ae (h.and (a1.and a2))
  filter_upwards [Measure.ae_ae_of_ae_prod h1] with V hV
  obtain ⟨t, h2, ⟨e1, e2⟩, e3, e4⟩ := hV.exists
  have e : Variables.sampled (Cell.stored N B) (split (V.1, t.1), split (V.2, t.2)) =
      values V := Prod.ext (Prod.ext e1.symm e2.symm) (Prod.ext e3.symm e4.symm)
  exact e ▸ h2

/-- About almost all cuts the view of almost every pair of clocks has the property. -/
theorem view_ae {C : ℝ → ℤ → AxisZ → AxisZ} {A : ℝ} {τ : Measure Cut} [IsProbabilityMeasure τ]
    (Rd : Reads α μ N B) (hC : Translates C)
    (hm : Measurable (fun w : ℝ × ℤ × AxisZ => C w.1 w.2.1 w.2.2)) {T : Set Copies}
    (h : ∀ᵐ V ∂μ.prod μ, values V ∈ T) : ∀ᵐ z ∂Ordered.jointLaw τ μ, view C A z ∈ T := by
  have hs := (MeasurePreserving.id (τ.prod τ)).skew_product (μc := μ.prod μ) (μd := μ.prod μ)
    (g := fun o X => lens hC A o X) (lens_meas hC hm)
    (ae_of_all _ fun o => (lens_law (A := A) Rd hC hm o).map_eq)
  exact (measurePreserving_snd.comp hs).quasiMeasurePreserving.ae h

end TetrominoDeposition.Exchange.Radii
