/-
Le Chen. The weighted strip bound on the original film. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripIntegralTransfer

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

open StripIntegral

theorem stripIntegral : StripIntegral := by
  intro T a l ν hT c
  obtain ⟨v, K, hv, hk, use⟩ := stripSection T a l ν hT
  refine ⟨v, K, hv, hk, ?_⟩
  intro α ρ _ hc μ X Q u side m z q W i B hW hB w D hw hd hw₀ hwX rep S F R E G Δ
  have ht : MeasurePreserving tape ρ μ := ⟨tape_meas, rfl⟩
  have hμ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff tape_meas.aemeasurable).mpr inferInstance
  have hi : iIndepFun wholeRow μ := film_rows_indep hc
  obtain ⟨_, _, hx, read, _, _, _⟩ := stripRefresh α ρ hc a l v
  have hr : Measurable R := frames_meas.prodMk flags_meas
  have he : MeasurableSet E := hr (avoid_visit_meas (strip_interval T a (a+l) ν W i) T u)
  have hg : Integrable G ρ :=
    (rampReader_two hc T u side m z q).integrable one_le_two
  have hΔ : Integrable Δ Q := change_int hx (spliceRows_mp ht hi S) hg
  have hb : ∀ᵐ f ∂ρ, |D f| ≤ 4*B := by
    apply from_sections hx hd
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
    refine Integrable.indicator ?_ he
    have hw' : ∀ᵐ f ∂ρ, ‖w f‖ ≤ 1 := hw₀.mono fun x h => by
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]
      exact h.2
    simpa only [mul_comm] using hD.abs.mul_bdd hw.aestronglyMeasurable hw'
  let H := fun p => max (|Δ p| - B) 0
  have hH : Integrable H Q := (hΔ.abs.sub (integrable_const B)).sup (integrable_const 0)
  refine average hx (strip_product_int hg (hw.mul hd) bound) hA hH ?_
  filter_upwards [use α ρ hc u side m z q, hw₀, hwX, rep] with f hf wh wi hrep
  obtain ⟨V, hv', hV, repr⟩ := hrep
  let Y := rampReader T u side m z q ∘ readChild a l v f
  let e := {x | avoidPath T u (readChild a l v f x) ∉ avoidFamily T F (readChild a l v f x)}
  obtain ⟨he', hd', _, _, _, estimate⟩ := hf.2.2 W i B V hW hB hv' hV
  have eqG (g : Film) : G (X f g) = Y (tape g) :=
    congrArg (rampReader T u side m z q) (read f g).symm
  have eqE (g : Film) : X f g ∈ E ↔ tape g ∈ e := by
    simp only [E, e, mem_ofPred_eq, read f g, R, X]
  refine transfer ht hf.1 hd' he' (fun g => G (X f g) * (w * D) (X f g))
    (fun g => A (X f g)) (fun p => H (f,p)) ?_ ?_ ?_ (estimate (w f) wh.1 wh.2)
  · filter_upwards [wi, repr] with g ew ed
    rw [Pi.mul_apply, eqG, ew, ed, mul_left_comm]
  · filter_upwards [wi, repr] with g ew ed
    unfold A
    by_cases h : X f g ∈ E
    · rw [indicator_of_mem h, indicator_of_mem ((eqE g).mp h), ew, ed]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt (eqE g).mpr h), mul_zero]
  · intro p
    change max (|G (X f p.1) - G (X f (spliceRows S p))| - B) 0 = _
    rw [eqG, eqG, spliceRows_tape]

end TetrominoDeposition.Cell
