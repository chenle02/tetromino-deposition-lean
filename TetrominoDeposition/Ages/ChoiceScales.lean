/-
Le Chen. Order of the path allowance, the larger tilt and the cap. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.TailChange
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}

lemma choice_scales {a M η A : ℝ} (ha : 0 < a) (hM : 2 ≤ M)
    (hη : 0 < η) (hA : 0 < A) :
    ∃ (N : ℕ) (L cap : ℝ), 3 ≤ N ∧ M ≤ N ∧ 4 ≤ (N:ℝ)*η ∧ 8*M ≤ (N:ℝ)*η ∧
      4 ≤ L ∧ (N:ℝ) ≤ L ∧ 4*A*N < L ∧ cap ∈ Ioo 0 a ∧ L*cap ≤ 1 := by
  obtain ⟨N,hN⟩ := exists_nat_ge (max 3 (max M (8*M/η)))
  obtain ⟨h₁,h₂,h₃⟩ := show 3 ≤ (N:ℝ) ∧ M ≤ N ∧ 8*M/η ≤ N by
    simpa only [max_le_iff] using hN
  have h₄ := (div_le_iff₀ hη).mp h₃
  let L := 4 + (N:ℝ) + 4*A*N
  have h₅ : 0 ≤ 4*A*N := by positivity
  have hL : 0 < L := by unfold L; positivity
  let cap := min (a/2) (1/L)
  have hc : cap ∈ Ioo (0:ℝ) a :=
    ⟨lt_min (half_pos ha) (one_div_pos.mpr hL),(min_le_left _ _).trans_lt (half_lt_self ha)⟩
  refine ⟨N,L,cap,by exact_mod_cast h₁,h₂,by linarith only [h₄,hM],h₄,?_,?_,?_,hc,?_⟩
  · unfold L; linarith only [h₁,h₅]
  · unfold L; linarith only [h₅]
  · unfold L; linarith only [h₁]
  exact (le_div_iff₀' hL).mp (min_le_right _ _)

end Diagram

end TetrominoDeposition.Ages
