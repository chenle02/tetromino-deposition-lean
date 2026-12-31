/-
Le Chen. One coupling on the physical product space, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.RecentClocksClosure.Units
public import TetrominoDeposition.Ages.StationaryGradient
public import TetrominoDeposition.Ages.StationaryProfileError
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell.Recent

open Ages Graphical Endgame

universe u

open StationaryPhysicalProof

variable {Ω : Type u} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {a J : ℝ}

/-- Apply the stationary gradient estimate on the sticky clock, translate
the tested bond, then exchange the two coordinates and rescale the profile.
The law of the pair used on the left does not depend on the tested site. -/
lemma stationary (line : LineInput.{u}) (kern : X.KernelInput)
    (grad : X.GradientInput a J) (ha : 0 < a) (hl : X.FlatLimit ν) (hi : X.Invariant ν)
    (r : Time) {L : ℝ}
    (cmp : ∀ t : ℝ, (X.α : ℝ)*r ≤ t → X.ageDistance 0 t ((X.α : ℝ)*r) ≤ X.d * L)
    (i : ℤ) :
    (∫ p, |(Ages.repin (fun j => height (X.N p.1) (X.B p.1) r j p.2) (i+1) -
      Ages.repin (fun j => height (X.N p.1) (X.B p.1) r j p.2) i) -
      bond (scores (X.N p.1) (marks (X.B p.1))) (initialWindow r) 0 i|
      ∂X.law.prod (physicalLaw X ν)) ≤ L := by
  have : IsProbabilityMeasure ν := hl.1
  let T := (X.α : ℝ)*r
  have ht : 0 ≤ T := mul_nonneg X.pos.le r.2
  have he := Diagram.stationary_gradient line kern grad ha hl hi ht cmp
  have h := ((Diagram.stationary_gradient_law line hi T i).comp
    continuous_abs.measurable).integral_eq.trans_le he
  apply le_of_mul_le_mul_left _ X.d_pos
  refine le_trans (le_of_eq ?_) h
  rw [← pair_map X ν, integral_map_equiv (pair X), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ ?_)
  intro z
  simp only [Function.comp_apply, pair_apply, Ages.repin, T, evolve_eq, first_gradient]
  conv_lhs => rw [← abs_of_pos X.d_pos, ← abs_mul]
  congr 1
  ring

end TetrominoDeposition.Cell.Recent
