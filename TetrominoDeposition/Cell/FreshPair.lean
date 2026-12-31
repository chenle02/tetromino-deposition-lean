/-
Le Chen. Variance contributions under subdivision of a time interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.GroupPieces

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

include hc in
lemma alternate_square (t s : Time) (X : FilmL ρ) :
    (∫ p : Film × Film, X (alternate t s p)^2 ∂ρ.prod ρ) = ‖X‖^2 := by
  rw [film_square]
  exact (ramp_pull (refresh_mp hc t s) (Lp.memLp X).integrable_sq.aemeasurable).integral_eq

lemma double_loss (t s : Time) (X : FilmL ρ) :
    (∫ p : Film × Film, (X p.1-X (alternate t s p))^2 ∂ρ.prod ρ) =
      2*pieceLoss hc t s X := by
  have hf : MeasurePreserving Prod.fst (ρ.prod ρ) ρ := measurePreserving_fst
  have hi : Integrable (fun p : Film × Film => (X p.1)^2) (ρ.prod ρ) :=
    ((Lp.memLp X).comp_measurePreserving hf).integrable_sq
  have hj := alternate_pair hc t s X X
  have hk : Integrable (fun p : Film × Film => (X (alternate t s p))^2) (ρ.prod ρ) :=
    (alternate_mem hc t s (Lp.memLp X)).integrable_sq
  have he : (∫ p : Film × Film, (X p.1)^2 ∂ρ.prod ρ) = ‖X‖^2 :=
    (ramp_pull hf (Lp.memLp X).integrable_sq.aemeasurable).integral_eq.trans
      (film_square X).symm
  have hn : Integrable (fun p : Film × Film => (X p.1)^2-2*(X p.1*X (alternate t s p)))
      (ρ.prod ρ) := hi.sub (hj.const_mul 2)
  simp_rw [sub_sq, mul_assoc (2:ℝ)]
  rw [integral_add hn hk,integral_sub hi (hj.const_mul 2),integral_const_mul,
    he,alternate_square hc,← proj_pair hc,proj_self]
  linarith only [proj_pythagoras hc t s X]

end Chord

end TetrominoDeposition.Cell
