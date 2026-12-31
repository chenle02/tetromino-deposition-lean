/-
Le Chen. Book, Chapters 4 and 16. Uses the companion's graphical search and clock APIs.
-/
module

public import TetrominoDeposition.Cell.ExtentMeas
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {e : Ω → ℕ → Prop} {D : Ω → ℕ} {a : ℝ}

lemma own_extent {v : ℕ → Prop} (zero : v 0) : v (extent v) := by
  classical
  rw [extent]
  split
  · next h =>
    cases eq : Nat.find h with
    | zero => exact zero
    | succ k => exact of_not_not (Nat.find_min h (show k < Nat.find h by omega))
  · exact zero

lemma atom_bound (zero : ∀ ω, e ω 0)
    (h : ∀ k, P.real {ω | e ω k} ≤ a^k / k.factorial)
    (hm : AEMeasurable D P) (he : ∀ ω, D ω = extent (e ω)) (k : ℕ) :
    (P.map D).real {k} ≤ a^k / k.factorial := by
  rw [measureReal_def, Measure.map_apply_of_aemeasurable hm (measurableSet_singleton k)]
  refine le_trans (measureReal_mono ?_) (h k)
  intro ω hω
  change D ω = k at hω
  change e ω k
  rw [← hω,he]
  exact own_extent (zero ω)

lemma exponential_atom (μ : Measure ℕ) (θ : ℝ)
    (hb : ∀ k : ℕ, μ.real {k} ≤ a^k / k.factorial) (k : ℕ) :
    μ.real {k} * Real.exp (θ * k) ≤ (Real.exp θ * a)^k / k.factorial := by
  apply le_trans (mul_le_mul_of_nonneg_right (hb k) (Real.exp_pos _).le)
  rw [mul_comm θ,Real.exp_natCast_mul,mul_pow,div_mul_eq_mul_div,mul_comm (a^k)]

end TetrominoDeposition.Cell
