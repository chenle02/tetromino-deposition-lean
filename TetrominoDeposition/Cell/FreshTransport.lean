/-
Le Chen. Variance contributions under subdivision of a time interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.SquareTransport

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

lemma RecordModel.fresh (hp : RecordModel P ρ J D B X) (t s : Time) :
    freshEnergy P D B t s = 2*pieceLoss hc t s X := by
  have hj := hp.law.prod hp.law
  have hf : MeasurePreserving Prod.fst (P.prod P) P := measurePreserving_fst
  have he : MeasurePreserving Prod.fst (ρ.prod ρ) ρ := measurePreserving_fst
  have hi : Integrable (fun p : Film × Film =>
      (X p.1-X (alternate t s p))^2) (ρ.prod ρ) :=
    (((Lp.memLp X).comp_measurePreserving he).sub
      (alternate_mem hc t s (Lp.memLp X))).integrable_sq
  refine Eq.trans ?_ ((ramp_pull hj hi.aemeasurable).integral_eq.trans (double_loss hc t s X))
  apply integral_congr_ae
  have hh := hp.pull_pair (refresh_mp hc t s) (K:=renewPiece t s) (renew_tape t s)
  filter_upwards [hf.quasiMeasurePreserving.ae hp.original,hh] with p hx hy
  exact congrArg (· ^ 2) (congrArg₂ (· - ·) hx hy)

include hc in
lemma RecordModel.fresh_sum (hp : RecordModel P ρ J D B X) (s : Time) (j : ℕ) :
    2*pieceEnergy P D B s j = ∑ i ∈ Finset.range j, freshEnergy P D B ((i:Time)*s) s := by
  rw [hp.full_loss hc,fineLoss,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [zero_add,hp.fresh hc]

end Chord

end TetrominoDeposition.Cell
