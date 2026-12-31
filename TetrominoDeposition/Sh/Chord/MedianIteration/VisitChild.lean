/-
Le Chen. P:sh-chord A4b. A common choice across all strips of a child. Book, Chapters 14 and
20. Adapted from Cell/StripVisitsEvent and StripVisitsChild.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Readback
public import TetrominoDeposition.Sh.Chord.MedianIteration.Joint
public import TetrominoDeposition.Sh.Chord.MedianIteration.Single.Integral
public import TetrominoDeposition.Cell.BandIndicator

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Link

open Graphical Cell
open Cell.Chord (SlideList kickAt endsBy pairing rampTail fromMedian recordScore side_measurable
  inStrip excessMoments)

namespace Marked

variable {μ : Measure Mark} {ρ : Measure Film} [IsProbabilityMeasure ρ]

lemma level (hc : Inputs μ ρ frames flags) (T : Time) (u : ℝ)
    (b : Bool) (m x : ℝ) :
    NullMeasurableSet {f | x < fromMedian b m ((recordScore T u ∘ tape) f)} ρ := by
  have := law_instance ρ
  exact nullMeasurableSet_lt aemeasurable_const
    ((side_measurable b m).comp_aemeasurable (MarkReplace.film_score_ae hc T u))

omit [IsProbabilityMeasure ρ] in
lemma flag {I w : Film → ℝ} (he : w =ᵐ[ρ] I) (Y : Film → ℝ) (b : Bool) (m x : ℝ) :
    ρ.real {f | w f = 1 ∧ f ∉ {e | x < fromMedian b m (Y e)}} =
      ρ.real {f | I f = 1 ∧ fromMedian b m (Y f) ≤ x} := by
  apply measureReal_congr
  filter_upwards [he] with f hf
  simp only [hf, not_lt]

lemma original (hc : Inputs μ ρ frames flags) (T : Time) (u : ℝ)
    (b : Bool) (m z q : ℝ) (D : Film → ℝ) :
    pairing ρ (rampTail b m z q ∘ recordScore T u ∘ tape) D =
      pairing ρ (rampReader T u b m z q) D := by
  apply integral_congr_ae
  have := law_instance ρ
  filter_upwards [MarkReplace.film_ready hc] with f hf
  simp only [comp_apply, rampReader_eq T u b m z q f hf]

lemma forChild (T a l : Time) (ν : ℝ) (ha : a+l ≤ T) :
    ∃ v : SlideList, (endsBy v l ∧ ∃ H : Finset Time, ∀ r ∈ Ioc 0 l, r ∉ H →
      kickAt v r = ⌊-ν*((T:ℝ)-a)+ν*r⌋) ∧
      ∀ (η : Measure Mark) [IsProbabilityMeasure η] (ρ : Measure Film) [IsProbabilityMeasure ρ],
        Inputs η ρ frames flags →
        ∀ (u : ℝ) (b : Bool) (m z q B R π C S : ℝ) (W L : ℕ),
          0 < W → 0 ≤ B → childChanges ρ η T a l u b m z q B R π C S →
          ∀ pick, selected ρ T u pick →
          ∀ (w : Film → ℝ) (Z : Catalogue → ℝ),
            Measurable w → (∀ f, w f = 0 ∨ w f = 1) →
            (∀ f g, w (refreshChild a l v f g) = w f) →
            Measurable Z → (∀ᵐ f ∂ρ, |Z (tape f)| ≤ 2*B) →
            ∀ i : ℤ,
              let G := rampTail b m z q ∘ recordScore T u ∘ tape
              let D := filmDiff ρ a l v W L Z i
              let E := visit T a l ν W i pick
              let Δ := change (refreshChild a l v) (inStrip W i)ᶜ (rampReader T u b m z q)
              let Q := ρ.prod (ρ.prod ρ)
              NullMeasurableSet E ρ ∧ Integrable D ρ ∧ (∀ᵐ f ∂ρ, |D f| ≤ 4*B) ∧
                Integrable Δ Q ∧ excessMoments Q Δ B R π C S ∧
                |pairing ρ G (w * D)| ≤
                  2*B * (∫ f, E.indicator (fun h => w h * |D h|) f ∂ρ) +
                  8*B * ∫ p, max (|Δ p| - B) 0 ∂Q := by
  obtain ⟨v,H,hv,hk,test⟩ := markStripIntegral T a l ν ha
  refine ⟨v, ⟨hv,H,hk⟩, ?_⟩
  intro η _ ρ _ hc u b m z q B R π C S W L hW hB h pick hp w Z hw h01 hi hm hb i G D E Δ Q
  obtain ⟨hd,_,hs⟩ := (stripReadback a l v hv η ρ hc W L B Z hW hB hm hb).2.2 i
  have hw' : ∀ᵐ f ∂ρ, 0 ≤ w f ∧ w f ≤ 1 := by
    apply Eventually.of_forall
    intro f
    rcases h01 f with h0 | h1 <;> simp [*]
  obtain ⟨he,hd',hb',hΔ,hp'⟩ := test η ρ hc u b m z q W i B hW hB pick hp w D hw hd hw'
    (.of_forall fun f => .of_forall (hi f)) hs
  refine ⟨he,hd',hb',hΔ,(changed_excess hc hv h (inStrip W i)ᶜ).2.2,?_⟩
  rw [show pairing ρ G (w * D) = _ from original hc T u b m z q (w * D)]
  exact hp'

end Marked

end TetrominoDeposition.Sh.Link
