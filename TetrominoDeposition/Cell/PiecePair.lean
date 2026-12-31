/-
Le Chen. Variance contributions under subdivision of a time interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.PieceLinearity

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

omit [IsProbabilityMeasure ρ] in
lemma film_inner (X Y : FilmL ρ) :
    inner ℝ X Y = ∫ f, X f*Y f ∂ρ := by
  simp only [L2.inner_def,Real.inner_apply]

omit [IsProbabilityMeasure ρ] in
lemma film_square (X : FilmL ρ) :
    ‖X‖^2 = ∫ f, (X f)^2 ∂ρ := by
  rw [← real_inner_self_eq_norm_sq,film_inner]
  simp only [pow_two]

include hc in
lemma alternate_pair (t s : Time) (X Y : FilmL ρ) :
    Integrable (fun p : Film × Film => X p.1*Y (alternate t s p)) (ρ.prod ρ) := by
  have he : MeasurePreserving Prod.fst (ρ.prod ρ) ρ := measurePreserving_fst
  exact ((Lp.memLp X).comp_measurePreserving he).integrable_mul
    (alternate_mem hc t s (Lp.memLp Y))

lemma proj_pair (t s : Time) (X Y : FilmL ρ) :
    inner ℝ X (projectPiece hc t s Y) =
      ∫ p : Film × Film, X p.1*Y (alternate t s p) ∂ρ.prod ρ := by
  rw [film_inner,integral_prod _ (alternate_pair hc t s X Y)]
  apply integral_congr_ae
  filter_upwards [proj_ae hc t s Y] with f hf
  rw [hf,integral_const_mul]
  rfl

lemma proj_symmetric (t s : Time) (X Y : FilmL ρ) :
    inner ℝ (projectPiece hc t s X) Y = inner ℝ X (projectPiece hc t s Y) := by
  rw [real_inner_comm,proj_pair,proj_pair]
  have hu := ramp_pull (swap_film_mp hc t s) (alternate_pair hc t s X Y).aemeasurable
  refine Eq.trans ?_ hu.integral_eq
  exact integral_congr_ae (Eventually.of_forall fun p => by
    simp only [Function.comp_apply,alternate,swapFilm,refresh_inverse,mul_comm])

end Chord

end TetrominoDeposition.Cell
