/-
Le Chen. A uniform positive chance of a shortfall at one output. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.ShortfallTruncate
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Cell

open Graphical

namespace Shortfall

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y U : Ω → ℝ} {b c C v δ K ρ d : ℝ} {n : ℕ}

lemma site (hb : 0 < b) (hc : 0 < c) (hC : 0 < C)
    (hi : Integrable Y P) (hm : (∫ ω, Y ω ∂P) ≤ v)
    (hl : c*b ≤ ∫ ω, |Y ω - ∫ w, Y w ∂P| ∂P)
    (hj : Integrable (fun ω => (Y ω-v)^2) P)
    (hu : (∫ ω, (Y ω-v)^2 ∂P) ≤ C*b^2) :
    c / (4*(8*C/c)) ≤ P.real {ω | Y ω < v-2*(c/16)*b} := by
  let K := 8*C/c
  have hK : 0 < K := by unfold K; positivity
  have h := hl.trans (truncate hi hm hj (by positivity : 0 < 2*(c/16)*b)
    (by positivity : 0 < K*b))
  have he : 2/(K*b) * (∫ ω, (Y ω-v)^2 ∂P) ≤ c*b/4 := by
    refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2/(K*b))).trans_eq ?_
    unfold K
    field_simp
    ring
  change c / (4*K) ≤ _
  rw [div_le_iff₀ (by positivity : 0 < 4*K)]
  apply le_of_mul_le_mul_right _ hb
  linarith

end Shortfall

end TetrominoDeposition.Cell
