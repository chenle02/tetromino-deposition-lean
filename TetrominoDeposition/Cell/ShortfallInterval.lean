/-
Le Chen. A single simultaneous score bound on a short interval. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.ShortfallFluctuation
public import TetrominoDeposition.Cell.ShortfallCompare
public import TetrominoDeposition.Cell.ScoreMGF

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Cell

open Graphical

namespace Shortfall

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y U : Ω → ℝ} {b c C v δ K ρ d : ℝ} {n : ℕ}

def near (n : ℕ) (y i : ℤ) := -(n:ℤ) ≤ i-y ∧ i-y ≤ n

lemma oscillation_le {y i : ℤ} (X : Profile ℝ) (h : near n y i) :
    X i - X y ≤ shortOsc n y X := by
  have h' := Finset.le_sup' (s := Finset.Icc (-(n:ℤ)) n)
    (fun j => |X (y+j) - X y|) (Finset.mem_Icc.mpr h)
  rw [show y+(i-y) = i by omega] at h'
  exact (le_abs_self _).trans h'

lemma block {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (h : MarkedClocks α P N M) (t : Time) (y : ℤ)
    (hs : ρ+ρ ≤ P.real {ω | scoreFromZero N (marks ∘ M) .output 0 y t ω < v-2*δ*b})
    (hu : P.real {ω | δ*b < shortOsc n y
      (fun i => scoreFromZero N (marks ∘ M) .output 0 i t ω)} ≤ ρ) :
    ρ ≤ P.real {ω | fieldOf (N ω) (M ω) ∈ low t (v-δ*b) (near n y)} := by
  let S := fun i => scoreFromZero N (marks ∘ M) .output 0 i t
  let E := {ω | fieldOf (N ω) (M ω) ∈ low t (v-δ*b) (near n y)}
  let F := {ω | δ*b < shortOsc n y (fun i => S i ω)}
  have he : P.real {ω | S y ω < v-2*δ*b} ≤ P.real (E ∪ F) := by
    apply real_event_le
    filter_upwards [search_event h.1] with ω hw
    intro hω
    change S y ω < v-2*δ*b at hω
    by_cases hf : ω ∈ F
    · exact Or.inr hf
    left
    refine (low_iff hw.1 hw.2 _).mpr fun i hi => ?_
    have h₁ := oscillation_le (fun j => S j ω) hi
    have h₂ : shortOsc n y (fun j => S j ω) ≤ δ*b := le_of_not_gt hf
    change S i ω ≤ v-δ*b
    linarith
  have hb := hs.trans (he.trans (measureReal_union_le E F))
  change P.real F ≤ ρ at hu
  change ρ ≤ P.real E
  linarith

end Shortfall

end TetrominoDeposition.Cell
