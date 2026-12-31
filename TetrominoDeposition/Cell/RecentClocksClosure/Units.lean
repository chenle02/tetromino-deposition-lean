/-
Le Chen. Physical windows for the common recent clocks, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.RecentClocksTarget
public import TetrominoDeposition.Cell.StationaryPhysical
public import TetrominoDeposition.Cell.BondLaws
public import TetrominoDeposition.Cell.FixedVarianceSites
public import TetrominoDeposition.Ages.SlabScore

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell.Recent

open Ages Graphical Endgame

universe u

variable {Ω : Type u} [MeasurableSpace Ω] (X : Diagram Ω)

lemma at_zero (t : Time) : moveWindow 0 (initialWindow t) = initialWindow t := by
  simp [moveWindow, initialWindow]

lemma slab_eq (s t : Time) :
    X.slab ((X.α : ℝ) * s) ((X.α : ℝ) * t) = moveWindow s (initialWindow t) := by
  simp only [Diagram.slab, StationaryPhysicalProof.physical_mul]

lemma first_slab (t : Time) :
    X.slab 0 ((X.α : ℝ) * t) = initialWindow t := by
  simpa only [NNReal.coe_zero, mul_zero, at_zero] using slab_eq X 0 t

lemma score_eq (s : Time) (ω : Ω) :
    X.score 0 ((X.α : ℝ) * s) 0 0 ω =
      X.d * FixedVariance.S X.N X.B s 0 ω - X.drift * ((X.α : ℝ) * s) := by
  rw [Diagram.score, first_slab, zero_div]
  rfl

lemma gradient_eq (s t : Time) (i : ℤ) (ω : Ω) :
    X.gradient ((X.α : ℝ) * s) ((X.α : ℝ) * t) 0 i ω =
      X.d * bond (scores (X.N ω) (marks (X.B ω))) (moveWindow s (initialWindow t)) 0 i := by
  rw [Diagram.gradient, slab_eq, zero_div]

lemma first_gradient (t : Time) (i : ℤ) (ω : Ω) :
    X.gradient 0 ((X.α : ℝ) * t) 0 i ω =
      X.d * bond (scores (X.N ω) (marks (X.B ω))) (initialWindow t) 0 i := by
  rw [Diagram.gradient, first_slab, zero_div]

lemma bond_integrable (w : Window) (i : ℤ) :
    Integrable (fun ω => bond (scores (X.N ω) (marks (X.B ω))) w 0 i) X.law :=
  bond_int (cell_inputs X.clocks) w 0 i

end TetrominoDeposition.Cell.Recent
