/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.RampInputs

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

variable {Y₀ W₀ : Time → ℝ}

lemma slide_price (hc : MarkedClocks α P N M)
    (hp : pieceLaw α P N M T w D A R π Y₀)
    (hs : (T:ℝ)/R ≤ (s:ℝ)) (hi : i < j) (hj : (j:Time)*s = T) (k : ℤ) :
    let U := fun ω => (N ω,marks (M ω))
    let F := recordScore T w ∘ U
    let G := recordScore T w ∘ slideRecord ((i:Time)*s) s k ∘ U
    P.real {ω | D*A*Y₀ s < |F ω-G ω|} ≤ R^(-(11000:ℝ))*π := by
  intro U F G
  obtain ⟨N',M',hc',hh,he⟩ := slide_copy hc ((i:Time)*s) s T k
  have hu := hp s hs i j hi hj N' M' hc' hh
  refine le_trans (le_of_eq (measureReal_congr ?_)) hu
  filter_upwards [he] with ω hw
  change D*A*Y₀ s < |F ω-recordScore T w (slideRecord ((i:Time)*s) s k (U ω))| ↔
    D*A*Y₀ s < |F ω-recordScore T w (N' ω,marks (M' ω))|
  rw [hw]

end Chord

end TetrominoDeposition.Cell
