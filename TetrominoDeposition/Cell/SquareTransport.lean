/-
Le Chen. Variance contributions under subdivision of a time interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.AverageTransport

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

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ρ] in
lemma transfer_sq {U : Ω → ℝ} (hj : MeasurePreserving J P ρ)
    (hu : U =ᵐ[P] ⇑X ∘ J) : (∫ ω, (U ω)^2 ∂P) = ‖X‖^2 := by
  rw [film_square]
  have hp := ramp_pull hj (Lp.memLp X).integrable_sq.aemeasurable
  exact (integral_congr_ae (hu.mono fun ω hw => congrArg (· ^ 2) hw)).trans hp.integral_eq

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ρ] in
lemma transfer_inner {U V : Ω → ℝ} {X' : FilmL ρ} (hj : MeasurePreserving J P ρ)
    (hu : U =ᵐ[P] ⇑X ∘ J) (hv : V =ᵐ[P] ⇑X' ∘ J) :
    (∫ ω, U ω * V ω ∂P) = inner ℝ X X' := by
  rw [film_inner]
  have hi : Integrable (fun f => X f*X' f) ρ :=
    (Lp.memLp X).integrable_mul (Lp.memLp X')
  refine Eq.trans ?_ (ramp_pull hj hi.aemeasurable).integral_eq
  exact integral_congr_ae (hu.mul hv)

lemma RecordModel.loss (hp : RecordModel P ρ J D B X) (t s : Time) :
    (∫ ω, (B (D ω)-pieceMean P D B t s ω)^2 ∂P) = pieceLoss hc t s X := by
  refine transfer_sq (X:=X-projectPiece hc t s X) hp.law ?_
  exact (hp.original.sub (hp.piece hc t s)).trans
    (hp.law.quasiMeasurePreserving.ae (Lp.coeFn_sub X (projectPiece hc t s X)).symm)

lemma RecordModel.full_loss (hp : RecordModel P ρ J D B X) (s : Time) (j : ℕ) :
    pieceEnergy P D B s j = fineLoss hc 0 s j X := by
  unfold pieceEnergy fineLoss
  simp only [zero_add]
  exact Finset.sum_congr rfl fun i _ => hp.loss hc ((i:Time)*s) s

end Chord

end TetrominoDeposition.Cell
