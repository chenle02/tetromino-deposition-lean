module

public import TetrominoDeposition.Cell.MassCompare

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

variable {ι : Type} {D : Set ClockField}

open scoped symmDiff

variable (g : Bins ι) {X : Ω → ClockField} {A C : Set ClockField}

/-- A finite approximation to A is constant on the observed count
vector. At most its disagreement with A is lost in the intersection. -/
lemma Bins.local_error (V : Set (ι → ℕ)) (n : ι → ℕ) :
    let m := fun D => g.massReal P X D n
    m A * m C ≤ m univ * (m (A ∩ C) + m ((g.counts ⁻¹' V) ∆ A)) := by
  let E := (g.counts ⁻¹' V) ∆ A
  let m := fun D => g.massReal P X D n
  have pos (D) : 0 ≤ m D := g.nonneg D n
  by_cases hn : n ∈ V
  · have hc : m C ≤ m (A ∩ C) + m E := by
      refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
      intro ω h
      by_cases ha : X ω ∈ A
      · exact Or.inl ⟨⟨ha,h.1⟩,h.2⟩
      · exact Or.inr ⟨Or.inl ⟨show g.counts (X ω) ∈ V by rw [h.2]; exact hn, ha⟩,h.2⟩
    exact mul_le_mul (g.le_total A n) hc (pos C) (pos _)
  · have ha : m A ≤ m E := by
      refine measureReal_mono ?_
      intro ω h
      exact ⟨Or.inr ⟨h.1,show g.counts (X ω) ∉ V by rw [h.2]; exact hn⟩,h.2⟩
    dsimp only
    rw [mul_comm]
    exact mul_le_mul (g.le_total C n) (ha.trans (le_add_of_nonneg_left (pos _))) (pos A) (pos _)

end TetrominoDeposition.Cell
