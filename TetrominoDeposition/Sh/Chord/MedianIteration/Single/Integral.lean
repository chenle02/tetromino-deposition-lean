/-
Le Chen. P:sh-chord A4b. The weighted single-strip integral for marked anchors. Use a common
winding plan and the given selection of maximizing routes. Book, Chapters 14 and 20.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Single.Section
public import TetrominoDeposition.Sh.Chord.MedianIteration.Retention.Agreement
public import TetrominoDeposition.Cell.PieceSections
public import TetrominoDeposition.Cell.MakeSlides

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link

open Graphical Cell
open Cell.Chord (moving_plan wholeRow stripDiff_bound strip_product_int section_two)

/-- The winding plan depends only on the child and velocity. Every prescribed
measurable maximizing route can be used for the visit test. -/
theorem markStripIntegral : MarkStripIntegral := by
  intro T a l ν _hT c
  obtain ⟨v,K,hv,hk⟩ := moving_plan l c ν
  refine ⟨v,K,hv,hk,?_⟩
  intro μ _ ρ _ hc ρ₀ X Q u side m z q W i B _hW hB pick hp w D hw hd hw₀ hwX rep S E G Δ
  have ht : MeasurePreserving Marked.tape ρ ρ₀ := ⟨Marked.tape_meas, rfl⟩
  have hρ₀ : IsProbabilityMeasure ρ₀ :=
    (Measure.isProbabilityMeasure_map_iff Marked.tape_meas.aemeasurable).mpr inferInstance
  have hi : iIndepFun wholeRow ρ₀ := Marked.film_rows_indep hc
  have hx : MeasurePreserving (uncurry X) (ρ.prod ρ) ρ := Marked.refreshChild_mp hc a l v
  have he : NullMeasurableSet E ρ := Marked.visit_null hc hp a l ν W i
  have hg : MemLp G 2 ρ := Marked.rampReader_two hc T u side m z q
  have hΔ : Integrable Δ Q :=
    Marked.Single.change_int hx (Marked.splice_mp hc S) (hg.integrable one_le_two)
  have hb : ∀ᵐ f ∂ρ, |D f| ≤ 4*B := by
    apply Marked.Single.from_sections hx hd
    filter_upwards [rep] with f hf
    obtain ⟨V, _, hV, repr⟩ := hf
    filter_upwards [repr, ht.quasiMeasurePreserving.ae (stripDiff_bound hi W hV i)] with g eg bg
    rw [eg]
    exact bg
  have hD : Integrable D ρ := (integrable_const (4*B)).mono' hd.aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using hb)
  refine ⟨he, hD, hb, hΔ, ?_⟩
  have bound : ∀ᵐ f ∂ρ, |(w * D) f| ≤ 4*B := by
    filter_upwards [hw₀, hb] with f hf bd
    rw [Pi.mul_apply, abs_mul, abs_of_nonneg hf.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hf.2).trans bd
  let A := E.indicator (fun h => w h * |D h|)
  have hA : Integrable A ρ := by
    refine Integrable.indicator₀ ?_ he
    have hw' : ∀ᵐ f ∂ρ, ‖w f‖ ≤ 1 := hw₀.mono fun x h => by
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]
      exact h.2
    simpa only [mul_comm] using hD.abs.mul_bdd hw.aestronglyMeasurable hw'
  let H := fun p => max (|Δ p| - B) 0
  have hH : Integrable H Q := (hΔ.abs.sub (integrable_const B)).sup (integrable_const 0)
  have hprod := strip_product_int (hg.integrable one_le_two) (hw.mul hd) bound
  refine Marked.Single.average hx hprod hA hH ?_
  have hgood := hx.quasiMeasurePreserving.ae (search_event hc.1)
  have hpay := hx.quasiMeasurePreserving.ae (hp.2.mono fun _ h => h.2)
  have agree := Marked.stripAgreement (T:=T) (a:=a) (ν:=ν) hv ⟨K,hk⟩ hc W i
  filter_upwards [hw₀, hwX, rep, (hx.integrable_comp_of_integrable hA).prod_right_ae,
    section_two (hg.comp_measurePreserving hx), Measure.ae_ae_of_ae_prod hgood,
    Measure.ae_ae_of_ae_prod hpay, agree] with f wh wi hrep ha hg' hf hp' he'
  obtain ⟨V, hv', hV, repr⟩ := hrep
  exact Marked.Single.sectionBound (T:=T) (ν:=ν) (u:=u) (side:=side) (m:=m) (z:=z) (q:=q)
    (pick:=pick) hc hB wh wi hv' hV repr ha hg' hf hp' he'

end TetrominoDeposition.Sh.Link
