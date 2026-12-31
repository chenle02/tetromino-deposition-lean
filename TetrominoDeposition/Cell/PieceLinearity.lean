/-
Le Chen. Variance contributions under subdivision of a time interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.PieceProjection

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

variable (hc : MarkedClocks α ρ frames flags)

lemma proj_sub (t s : Time) (X Y : FilmL ρ) :
    projectPiece hc t s (X-Y) = projectPiece hc t s X-projectPiece hc t s Y := by
  apply Lp.ext
  refine (proj_ae hc t s _).trans ((pieceAvg_congr hc t s (Lp.coeFn_sub X Y)).trans ?_)
  refine EventuallyEq.trans ?_ (Lp.coeFn_sub _ _).symm
  have hx := (alternate_mem hc t s (Lp.memLp X)).integrable one_le_two
  have hy := (alternate_mem hc t s (Lp.memLp Y)).integrable one_le_two
  filter_upwards [hx.prod_right_ae,hy.prod_right_ae,proj_ae hc t s X,proj_ae hc t s Y]
    with f hf hg h₁ h₂
  rw [Pi.sub_apply,h₁,h₂]
  exact integral_sub hf hg

lemma proj_idem (t s : Time) (X : FilmL ρ) :
    projectPiece hc t s (projectPiece hc t s X) = projectPiece hc t s X := by
  apply Lp.ext
  refine (proj_ae hc t s _).trans ((pieceAvg_congr hc t s (proj_ae hc t s X)).trans ?_)
  refine EventuallyEq.trans ?_ (proj_ae hc t s X).symm
  exact Eventually.of_forall fun f => by simp [pieceAvg,refresh_overwrite]

end Chord

end TetrominoDeposition.Cell
