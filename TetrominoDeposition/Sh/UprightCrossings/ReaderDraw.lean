/-
Le Chen. T:sh-order, I13e–g. D3. A uniform choice of changes preserves their common
density bound. Book, Chapter 20. Adapts Sh.AnchorCrossings.ReaderDraw.
-/
module

public import TetrominoDeposition.Sh.UprightCrossingsTarget
public import TetrominoDeposition.Shells.Lines.Choice

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Function
open scoped Classical ENNReal
namespace TetrominoDeposition.Sh.Upright.Crossing.Reader

open Shells.Diameter (Region)
open Shells.Lines (Clock Adds Change drawn drawn_mem drawn_prob)

variable {β V ι : Type} [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace V] {Q : Region} {U : β → Clock → V → Points}
    {f : β → Clock → V → Clock}

/-- The choice is shared by the points and the modified clock. -/
def draw {α : Type} (g : β → Clock → V → α) (X : Clock) (s : V × β) := g s.2 X s.1

private lemma draw_meas (h : ∀ b, Change Q (U b) (f b)) :
    Measurable (uncurry (draw f)) := by
  have hm : Measurable (fun w : (Clock × V) × β => f w.2 w.1.1 w.1.2) :=
    measurable_from_prod_countable_left fun b => (h b).meas
  have hg : Measurable (fun w : Clock × V × β => ((w.1,w.2.1),w.2.2)) :=
    (measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd
  exact hm.comp hg

lemma draw_change (h : ∀ b, Change Q (U b) (f b))
    (hm : ∀ b X x u, u ∈ U b X x → u.2.2 = true) :
    Change Q (draw U) (draw f) ∧ ∀ X x u, u ∈ draw U X x → u.2.2 = true :=
  ⟨⟨draw_meas h,fun X Y he x => (h x.2).reads X Y he x.1,
    fun X x => (h x.2).inside X x.1,fun X x => (h x.2).distinct X x.1,
    fun X x => (h x.2).adds X x.1,fun X x => (h x.2).stays X x.1⟩,
    fun X x => hm x.2 X x.1⟩

private lemma simultaneous {W : Type} [MeasurableSpace W] {g : Clock → W → Clock}
    (hg : Measurable (uncurry g)) :
    Measurable (fun w : (ι → Clock) × W => fun i => g (w.1 i) w.2) :=
  Measurable.of_eval fun i => by
    have hm : Measurable (fun w : (ι → Clock) × W => (w.1 i,w.2)) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
    exact hg.comp hm

/-- Put the choice first when integrating. For the almost sure assertion,
intersect the finite family of full-measure sets before drawing. -/
theorem draw_law {Θ : Measure (ι → Clock)} [IsProbabilityMeasure Θ] {ν : Measure V}
    [IsProbabilityMeasure ν] {L : Finset β} {B : ℝ≥0∞} (hL : L.Nonempty)
    (h : ∀ b, Change Q (U b) (f b))
    (ha : ∀ b ∈ L, ∀ᵐ w ∂Θ.prod ν, ∀ i,
      Adds (U b (w.1 i) w.2) (w.1 i) (f b (w.1 i) w.2))
    (hd : ∀ b ∈ L, (Θ.prod ν).map (fun w i => f b (w.1 i) w.2) ≤ B • Θ) :
    (∀ᵐ w ∂Θ.prod (ν.prod (drawn L)), ∀ i,
      Adds (draw U (w.1 i) w.2) (w.1 i) (draw f (w.1 i) w.2)) ∧
    (Θ.prod (ν.prod (drawn L))).map (fun w i => draw f (w.1 i) w.2) ≤ B • Θ := by
  have : IsProbabilityMeasure (drawn L) := drawn_prob hL
  constructor
  · have hall : ∀ᵐ w ∂Θ.prod ν, ∀ b : ↥L, ∀ i,
        Adds (U b (w.1 i) w.2) (w.1 i) (f b (w.1 i) w.2) :=
      ae_all_iff.mpr fun b => ha b b.2
    have ht := ((measurePreserving_prodAssoc Θ ν (drawn L)).symm _).quasiMeasurePreserving
    have h₁ := ht.ae (Measure.quasiMeasurePreserving_fst.ae hall)
    have h₂ := ht.ae (Measure.quasiMeasurePreserving_snd.ae (drawn_mem (L := L)))
    filter_upwards [h₁,h₂] with w hw hx
    exact hw ⟨w.2.2,hx⟩
  · have hs : MeasurePreserving (fun w : β × (ι → Clock) × V => (w.2.1,w.2.2,w.1))
        ((drawn L).prod (Θ.prod ν)) (Θ.prod (ν.prod (drawn L))) :=
      (measurePreserving_prodAssoc Θ ν (drawn L)).comp Measure.measurePreserving_swap
    have hm := simultaneous (ι := ι) (draw_meas h)
    refine Measure.le_iff.mpr fun A hA => ?_
    rw [Measure.map_apply hm hA,← hs.measure_preimage (hm hA).nullMeasurableSet,
      Measure.prod_apply (hs.measurable (hm hA))]
    calc
      _ ≤ ∫⁻ _, (B • Θ) A ∂drawn L := by
        refine lintegral_mono_ae ?_
        filter_upwards [drawn_mem (L := L)] with b hb
        have h₁ := hd b hb A
        rw [Measure.map_apply (simultaneous (h b).meas) hA] at h₁
        exact h₁
      _ = (B • Θ) A := by rw [lintegral_const,measure_univ,mul_one]

end TetrominoDeposition.Sh.Upright.Crossing.Reader
