/-
Le Chen. Variance contributions under subdivision of a time interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.EffectTransport

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {T t s d l u h : Time} {i j k n : ℕ}
  {a w x y z p c A C S Y π : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}

variable {J : Ω → Film} {D : Ω → Catalogue} {B : Catalogue → ℝ} {X : FilmL ρ}
  {L : Film × Film → Film} {Z : Ω × Ω → ℝ}

variable (hc : MarkedClocks α ρ frames flags)

include hc in
lemma RecordModel.count (hp : RecordModel P ρ J D B X)
    (hl : (n:Time)*l = s) (j : ℕ) :
    2*pieceEnergy P D B s j ≤ pieceEnergy P D B l (j*n)+childEnergy P D B s l j n := by
  rw [hp.full_loss hc,hp.full_loss hc,hp.child_sum hc hl]
  exact count_group hc hl j X

include hc in
lemma RecordModel.initial {Φ : ℝ → ℝ}
    (hp : RecordModel P ρ J D (Φ ∘ recordScore T w) X)
    (ht : (j:Time)*s = T) :
    variance ((Φ ∘ recordScore T w) ∘ D) P ≤ pieceEnergy P D (Φ ∘ recordScore T w) s j := by
  have he : ⇑X =ᵐ[ρ] Φ ∘ filmScore T w := hp.value
  rw [hp.score_law.variance_eq,terminal_cost hc he,hp.full_loss hc,← ht]
  exact count_fine hc _ _ _ _

end Chord

end TetrominoDeposition.Cell
