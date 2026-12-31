/-
Le Chen. The junction on a maximizing path. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.JunctionError
public import TetrominoDeposition.Cell.JunctionScale

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace Junction

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits} {g : ℝ → ℝ} {h : TailParameters}
  {n : Counts} {b : Marks} {T d : Time} {x : ℤ} {a u ν p q R A S W w L : ℝ}

def lastValue (N : Ω → Counts) (M : Ω → Bits) (d T : Time) (w : ℝ) (ω : Ω) :=
  lineScore (N ω) (marks (M ω)) 0 (moveWindow d (initialWindow T)) .output w

lemma last_law (hm : MarkedClocks α P N M) (d T : Time) (w : ℝ) :
    IdentDistrib (lastValue N M d T w) (scoreFromZero N (marks ∘ M) .output w 0 T) P P :=
  (field_split (cell_inputs hm) d).2.comp (observe_meas .output w T 0).fst

def lastError (N : Ω → Counts) (M : Ω → Bits) (g : ℝ → ℝ) (d T : Time)
    (w : ℝ) (ω : Ω) := |lastValue N M d T w ω - (T:ℝ)*g w|

lemma last_error (hm : MarkedClocks α P N M) (ho : RangeOrder h q R A)
    (ht : 1 ≤ (T:ℝ)) (hu : |u| < a) (hk : h.K ∈ usable P N M h a q)
    (d : Time) :
    let g := velocity P N (marks ∘ M)
    let S := heightScale h g a u T 1
    rangeSlope g a u T S R w →
      Integrable (lastError N M g d T w) P ∧
      (∫ ω, lastError N M g d T w ω ∂P) ≤ 208*S := by
  intro g S hw
  have hl := (last_law hm d T w).comp
    (show Measurable (fun x : ℝ => |x - (T:ℝ)*g w|) by fun_prop)
  obtain ⟨hi,he⟩ := error hm ho.valid (by linarith only [ho.moment] : 8 ≤ q) ht hw.1 hk
  refine ⟨hl.integrable_iff.mpr hi,hl.integral_eq.trans_le (he.trans ?_)⟩
  have hy := test_height ho (cell_convex hm) (cell_even hm) hu ht hw
  change 13*heightScale h g a w T 1 ≤ 208*heightScale h g a u T 1
  unfold g
  linarith only [hy]

end Junction

end TetrominoDeposition.Cell
