/-
Le Chen. A single plan for every strip of a child. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripVisitsChange
public import TetrominoDeposition.Cell.StripIntegralClosure
public import TetrominoDeposition.Cell.StripReadbackClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripVisits

lemma child (T a l : Time) (ν : ℝ) (ha : a+l ≤ T) :
    ∃ v : SlideList, (endsBy v l ∧ ∃ H : Finset Time, ∀ r ∈ Ioc 0 l, r ∉ H →
      kickAt v r = ⌊-ν*((T:ℝ)-a)+ν*r⌋) ∧
      ∀ (α : unitInterval) (ρ : Measure Film) [IsProbabilityMeasure ρ],
        MarkedClocks α ρ frames flags →
        ∀ (u : ℝ) (b : Bool) (m z q B R π C S : ℝ) (W L : ℕ),
          0 < W → 0 ≤ B → childChanges ρ α T a l u b m z q B R π C S →
          ∀ (w : Film → ℝ) (Z : Counts × Bits → ℝ),
            Measurable w → (∀ f, w f = 0 ∨ w f = 1) →
            (∀ f g, w (refreshChild a l v f g) = w f) →
            Measurable Z → (∀ᵐ f ∂ρ, |Z (frames f,flags f)| ≤ 2*B) →
            ∀ i : ℤ,
              let G := rampTail b m z q ∘ recordScore T u ∘ tape
              let D := filmDiff ρ a l v W L Z i
              let E := filmVisit T a l u ν W i
              let Δ := delta T a l v u b m z q W i
              let Q := ρ.prod (ρ.prod ρ)
              MeasurableSet E ∧ Integrable D ρ ∧ (∀ᵐ f ∂ρ, |D f| ≤ 4*B) ∧
                Integrable Δ Q ∧ excessMoments Q Δ B R π C S ∧
                |pairing ρ G (w * D)| ≤
                  2*B * (∫ f, E.indicator (fun h => w h * |D h|) f ∂ρ) +
                  8*B * ∫ p, max (|Δ p| - B) 0 ∂Q := by
  obtain ⟨v,H,hv,hk,visit⟩ := stripIntegral T a l ν ha
  refine ⟨v, ⟨hv,H,hk⟩, ?_⟩
  intro α ρ _ hc u b m z q B R π C S W L hW hB h w Z hw h01 hi hm hb i G D E Δ Q
  obtain ⟨hd,_,hs⟩ := (stripReadback a l v hv α ρ hc W L B Z hW hB hm hb).2.2 i
  have hw' : ∀ᵐ f ∂ρ, 0 ≤ w f ∧ w f ≤ 1 := by
    apply Eventually.of_forall
    intro f
    rcases h01 f with h0 | h1 <;> simp [*]
  obtain ⟨he,hd',hb',hΔ,hp⟩ := visit α ρ hc u b m z q W i B hW hB w D hw hd hw'
    (.of_forall fun f => .of_forall (hi f)) hs
  refine ⟨he,hd',hb',hΔ,excess hc hv ha h W i,?_⟩
  rw [show pairing ρ G (w * D) = _ from original hc T u b m z q (w * D)]
  exact hp

end StripVisits

end TetrominoDeposition.Cell
