/-
Le Chen. Variance contributions under subdivision of a time interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.PiecePair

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

def twoReplacements (t s u d : Time) (p : Film × Film × Film) :=
  refresh u d (refresh t s p.1 p.2.1) p.2.2

include hc in
lemma twice_mp (t s u d : Time) :
    MeasurePreserving (twoReplacements t s u d) (ρ.prod (ρ.prod ρ)) ρ := by
  have h := ((refresh_mp hc u d).comp ((refresh_mp hc t s).prod (MeasurePreserving.id ρ))).comp
    (left_assoc ρ ρ ρ)
  exact h

lemma nested_ae (t s u d : Time) (X : FilmL ρ) :
    ⇑(projectPiece hc t s (projectPiece hc u d X)) =ᵐ[ρ]
      (fun f => ∫ g, ∫ v, X (refresh u d (refresh t s f g) v) ∂ρ ∂ρ) :=
  (proj_ae hc t s _).trans (pieceAvg_congr hc t s (proj_ae hc u d X))

include hc in
lemma nested_sections (t s u d : Time) (X : FilmL ρ) :
    ∀ᵐ f ∂ρ, Integrable (fun p : Film × Film =>
      X (refresh u d (refresh t s f p.1) p.2)) (ρ.prod ρ) :=
  (((Lp.memLp X).comp_measurePreserving (twice_mp hc t s u d)).integrable
    one_le_two).prod_right_ae

lemma proj_comm (ht : t+s ≤ u) (d : Time) (X : FilmL ρ) :
    projectPiece hc t s (projectPiece hc u d X) =
      projectPiece hc u d (projectPiece hc t s X) := by
  apply Lp.ext
  refine (nested_ae hc t s u d X).trans (EventuallyEq.trans ?_
    (nested_ae hc u d t s X).symm)
  filter_upwards [nested_sections hc t s u d X] with f hf
  rw [integral_integral_swap (f:=fun g v => X (refresh u d (refresh t s f g) v)) hf]
  simp only [refresh_commute ht]

end Chord

end TetrominoDeposition.Cell
