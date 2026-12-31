/-
Le Chen. Positive association of the scores at two slopes in the form used for nearby slopes:
proof of `ScoreAssociation`. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.AssociationTarget
public import TetrominoDeposition.Speed.AssociationEvents
public import TetrominoDeposition.Speed.LevelAssociation
public import TetrominoDeposition.Cell.MeanHinge

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Speed

open Graphical Cell

/-- Threshold events of a.e. equal functions are a.e. equal. -/
lemma lt_set_ae {S : Type*} [MeasurableSpace S] {P : Measure S} {f g : S → ℝ}
    (e : f =ᵐ[P] g) (r : ℝ) : {ω | r < f ω} =ᵐ[P] {ω | r < g ω} :=
  e.mono fun ω hω => by change (r < f ω ↔ r < g ω); rw [hω]

theorem scoreAssociation.{v} : ScoreAssociation.{v} := by
  intro α hα S _ P _ N B h u θ z t c X Y
  have hX : Integrable X P := Competition.score_int h t z (u + θ)
  have hY : Integrable Y P := Competition.score_int h t z (u - θ)
  refine ⟨hX, hY, ?_⟩
  set X' := hX.aemeasurable.mk X
  set Y' := hY.aemeasurable.mk Y
  have mX : Measurable X' := hX.aemeasurable.measurable_mk
  have mY : Measurable Y' := hY.aemeasurable.measurable_mk
  have eX : X =ᵐ[P] X' := hX.aemeasurable.ae_eq_mk
  have eY : Y =ᵐ[P] Y' := hY.aemeasurable.ae_eq_mk
  have hA := lt_set_ae eX c
  have ha : ∀ r : ℝ, P.real {ω | c < X' ω} * P.real {ω | r < Y' ω} ≤
      P.real {ω | c < X' ω ∧ r < Y' ω} := by
    intro r
    have k := event_assoc hα h (u + θ) (u - θ) c r z t
    have hB := lt_set_ae eY r
    rw [measureReal_congr hA, measureReal_congr hB,
      show {ω | c < X ω ∧ r < Y ω} = {ω | c < X ω} ∩ {ω | r < Y ω} from rfl,
      measureReal_congr (hA.inter hB)] at k
    exact k
  have key := level_assoc mX mY (hY.congr eY) ha
  rw [integral_congr_ae eY, setIntegral_congr_set hA,
    integral_congr_ae (ae_restrict_of_ae eY), measureReal_congr hA]
  exact key

end TetrominoDeposition.Speed
