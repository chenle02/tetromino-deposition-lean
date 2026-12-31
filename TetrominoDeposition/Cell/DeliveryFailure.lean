/-
Le Chen. Tracking from a fixed terminal through successive fresh intervals. Book, Chapter 14.
Physical units.
-/
module

public import TetrominoDeposition.Cell.DeliverProbe
public import TetrominoDeposition.Cell.OneCellLaw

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
  {n : Counts} {b : Marks} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r : ℝ}

def failedAt (N : Ω → Counts) (M : Ω → Bits) (t l : Time) (A : ℤ → Prop)
    (V : ℤ → ℝ) (y : ℤ) (c : ℝ) :=
  {ω | ¬ delivers (N ω) (marks (M ω)) t l y A V c}

lemma rejected_past (hc : MarkedClocks α P N M) (ht : t ≤ l)
    (A : ℤ → Prop) (V : ℤ → ℝ) (y : ℤ) (c : ℝ) :
    (atCut l ∘ recordOf N (marks ∘ M)) ⁻¹' (rejected ⟨(t,l),ht⟩ A V y c) =ᵐ[P]
      failedAt N M t l A V y c := by
  filter_upwards [search_event hc.1] with ω h
  exact rejected_iff h.1 (marks (M ω)) ht A V y c

lemma failure_meas (hc : MarkedClocks α P N M) (ht : t ≤ l)
    (A : ℤ → Prop) (V : ℤ → ℝ) (y : ℤ) (c : ℝ) :
    NullMeasurableSet (failedAt N M t l A V y c) P :=
  (((atCut_meas l).comp (record_meas (cell_inputs hc))) (rejected_meas ⟨(t,l),ht⟩ A V y c)
    ).nullMeasurableSet.congr (rejected_past hc ht A V y c)

end Chord

end TetrominoDeposition.Cell
