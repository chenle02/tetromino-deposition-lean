/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.TailRelevance
public import TetrominoDeposition.Cell.EnvelopeGrowth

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
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {T t s d l : Time} {i j : ℕ} {k : ℤ} {b : Bool}
  {v B : ℝ → ℝ} {F G U V : Ω → ℝ} {E : Set Ω}
  {a w h X e c D q r g m z x y p ε δ Z A C L R S W π Y : ℝ}

lemma tail_fact (hH : H.Valid) (hv : ConvexOn ℝ univ v)
    (he : ∀ x, v (-x) = v x) (hw : |w| < a) (ht : 1 ≤ X) (hq : 8 ≤ q)
    (hA : 1 ≤ A) (ht' : 3*A*D ≤ X^H.δ)
    (h₁ : heightScale H v a w X 1 ≤ longScale H.δ X)
    (hl : losesMedian P F m q A (envelope H v a w X))
    (hc : CeilingLaw P F m q (D*longScale H.δ X)) :
    ∃ (b : Bool) (z r : ℝ), Relevant H v a w X r ∧
      rampLevel P F (envelope H v a w X) b m z q r A (Real.exp 8)
        (heightScale H v a w X r) := by
  have hf := envelope_controlled hH hv he hw ht
  obtain ⟨b,z,r,hs⟩ := choose_level hf hq hA hl hc
  refine ⟨b,z,r,⟨hw,h₁,hs.large,hs.relevant hH hw ht (by linarith) hA ht' hc⟩,
    hs.pos,hs.law,hs.top,hs.first,hs.second hf (by linarith [hH.room,hH.hδ]) hA,?_⟩
  intro i hi
  simpa only [hs.law] using band_level hf hs.pos hq hs.top hi

end Chord

end TetrominoDeposition.Cell
