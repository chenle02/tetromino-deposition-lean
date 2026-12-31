/-
Le Chen. Variance contributions under subdivision of a time interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.RefreshTwice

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

lemma nested_collapse {J : Film × Film → Film}
    (hj : MeasurePreserving J (ρ.prod ρ) ρ) (X : FilmL ρ)
    (h : ∀ f g v, refresh u d (refresh t s f g) v = J (f,attachFilm l g v)) :
    ⇑(projectPiece hc t s (projectPiece hc u d X)) =ᵐ[ρ]
      (fun f => ∫ g, X (J (f,g)) ∂ρ) := by
  refine (nested_ae hc t s u d X).trans ?_
  have hi := ((Lp.memLp X).comp_measurePreserving hj).integrable one_le_two
  filter_upwards [nested_sections hc t s u d X,hi.prod_right_ae] with f hf hg
  have he := ramp_pull (attach_mp hc l) (F:=fun g => X (J (f,g))) hg.aemeasurable
  refine Eq.trans ?_ he.integral_eq
  refine (integral_prod _ hf).symm.trans ?_
  exact integral_congr_ae (Eventually.of_forall fun p => congrArg (fun q => X q) (h f p.1 p.2))

lemma proj_adjacent (t s d : Time) (X : FilmL ρ) :
    projectPiece hc t s (projectPiece hc (t+s) d X) = projectPiece hc t (s+d) X := by
  apply Lp.ext
  exact (nested_collapse hc (refresh_mp hc t (s+d)) X (l:=s)
    (fun f g v => refresh_follow t s d f g v)).trans (proj_ae hc t (s+d) X).symm

end Chord

end TetrominoDeposition.Cell
