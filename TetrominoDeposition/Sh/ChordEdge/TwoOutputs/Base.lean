/- Le Chen. P:sh-chord, B4. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.ChordEdge.NearTarget
public import TetrominoDeposition.Sh.ChordEdge.TwoOutputsTarget

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Sh.ChordEdge.TwoOutputs
open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure Mark} [IsProbabilityMeasure μ] {N : Ω → Counts} {B : Ω → Marks}

/-- Expected absolute separation after adding an arbitrary difference in
normalized rewards. The outputs are ordered right minus left. -/
def diff (μ : Measure Mark) (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks)
    (M s : ℝ) (i j : ℤ) (x : ℝ) : ℝ :=
  ∫ ω, |x + (chordScore μ N B s 0 j ω - chordScore μ N B s 0 i ω) / M| ∂P

def offset (μ : Measure Mark) (N : Ω → Counts) (B : Ω → Marks)
    (χ : Counts × Marks → ℤ × ℤ) (r : ℝ) (i : ℤ) (ω : Ω) : ℤ :=
  (readChoice χ (chordTime μ r) i N B ω).1

def prize (μ : Measure Mark) (N : Ω → Counts) (B : Ω → Marks)
    (χ : Counts × Marks → ℤ × ℤ) (r : ℝ) (i : ℤ) (ω : Ω) : ℝ :=
  (readChoice χ (chordTime μ r) i N B ω).2

end TetrominoDeposition.Sh.ChordEdge.TwoOutputs
