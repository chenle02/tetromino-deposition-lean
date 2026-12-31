/-
Le Chen. Joining prescribed sites and controlling many terminals. Book, Chapter 14. Physical
units at fixed positive fraction.
-/
module

public import TetrominoDeposition.Cell.PassageTest

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C : ℝ}

lemma connection_failure (hc : MarkedClocks α P N M)
    (t d : Time) (x y : ℤ) (c : ℝ) :
    (resumeAt t ∘ recordOf N (marks ∘ M)) ⁻¹' (connectsAt d x y c)ᶜ =ᵐ[P]
      joinFailure N M t d x y c := by
  filter_upwards [search_event hc.1] with ω hn
  exact not_congr (connects_after hn.1 (marks (M ω)) t d x y c)

lemma prescribed_shift (hc : MarkedClocks α P N M)
    (t d : Time) (x y : ℤ) (c : ℝ) :
    NullMeasurableSet (joinFailure N M t d x y c) P ∧
      P.real (joinFailure N M t d x y c) = P.real (missedLink N M d x y c) := by
  have hi := cell_inputs hc
  have he := connection_failure hc t d x y c
  have hm := (connects_meas d x y c).compl
  refine ⟨((((resume_meas t).comp (record_meas hi)) hm).nullMeasurableSet.congr he),?_⟩
  rw [← measureReal_congr he]
  refine Eq.trans (congrArg ENNReal.toReal ((cut_inputs hi t).2.measure_mem_eq hm))
    (measureReal_congr ?_)
  filter_upwards [search_event hc.1] with ω hn
  exact not_congr (connects_iff hn.1 (marks (M ω)) d x y c)

end Chord

end TetrominoDeposition.Cell
