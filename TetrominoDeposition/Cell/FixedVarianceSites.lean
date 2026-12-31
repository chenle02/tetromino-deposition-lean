/-
Le Chen. Variance and the physical scale at fixed fraction. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.FixedVarianceTarget
public import TetrominoDeposition.Cell.ScoreClosure
public import TetrominoDeposition.Cell.AgeDifference
public import TetrominoDeposition.Cell.FlatScore

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace FixedVariance

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

abbrev S (N : Ω → Counts) (M : Ω → Bits) (t : Time) (y : ℤ) :=
  scoreFromZero N (marks ∘ M) .output 0 y t

def deviation (P : Measure Ω) (X : Ω → ℝ) :=
  ∫ ω, |X ω - ∫ w, X w ∂P| ∂P

omit [IsProbabilityMeasure P] in
lemma same_dev {X Y : Ω → ℝ} (h : IdentDistrib X Y P P) :
    deviation P X = deviation P Y := by
  unfold deviation
  rw [h.integral_eq]
  exact (h.comp (show Measurable (fun x : ℝ => |x - ∫ w, Y w ∂P|) by fun_prop)).integral_eq

lemma site_law (hm : MarkedClocks α P N M) (t : Time) (y : ℤ) :
    IdentDistrib (S N M t y) (S N M t 0) P P := by
  have hh := (scoreLaws.2.2 (cellLaw α) Ω P N (marks ∘ M) (cell_inputs hm)).1 y
  let proj := fun F : ScoreField => (F 0 (initialWindow t) .output 0).1
  have hp : Measurable proj := measurable_id.eval.eval.eval.eval.fst
  simpa only [Function.comp_def,proj,shift,zero_add] using! hh.comp hp

lemma site_integrable (hm : MarkedClocks α P N M) (t : Time) (y : ℤ) :
    Integrable (S N M t y) P :=
  ((scoreLaws.2.2 (cellLaw α) Ω P N (marks ∘ M) (cell_inputs hm)).2
    y (initialWindow t) .output 0).1

lemma site_eq (hm : MarkedClocks α P N M) (t : Time) (y : ℤ) :
    (fun ω => height (N ω) (M ω) t y 0) =ᵐ[P] S N M t y := by
  filter_upwards [search_event hm.1] with ω hω
  exact (flat_window hω.1 (marks (M ω)) (initialWindow t) y).symm

end FixedVariance

end TetrominoDeposition.Cell
