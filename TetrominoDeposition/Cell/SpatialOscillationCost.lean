/-
Le Chen. Spatial oscillations on the integer line. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.SpatialOscillationTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical Endgame Gaussian

namespace SpatialOscillation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : Ω → Profile ℝ} {K : ℕ → ℝ} {p : ℕ}

structure Cost (P : Measure Ω) (f : Ω → ℝ) (A : ℝ) : Prop where
  int : Integrable f P
  bound : (∫ ω, f ω ∂P) ≤ A

variable {f g : Ω → ℝ} {A B : ℝ}

lemma Cost.add (hf : Cost P f A) (hg : Cost P g B) :
    Cost P (fun ω => f ω + g ω) (A+B) := by
  refine ⟨hf.int.add hg.int, ?_⟩
  rw [integral_add hf.int hg.int]
  exact add_le_add hf.bound hg.bound

lemma Cost.scale (hf : Cost P f A) {c : ℝ} (hc : 0 ≤ c) :
    Cost P (fun ω => c * f ω) (c*A) := by
  refine ⟨hf.int.const_mul c, ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hf.bound hc

lemma Cost.of_le (hg : Cost P g B) (hm : AEMeasurable f P)
    (h₀ : ∀ ω, 0 ≤ f ω) (h : ∀ ω, f ω ≤ g ω) (hB : B ≤ A) : Cost P f A := by
  have hi := hg.int.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h₀ ω)]
    exact h ω)
  exact ⟨hi, (integral_mono hi hg.int h).trans (hg.bound.trans hB)⟩

lemma step_cost (h : SpatialMoments P X K) (hp : 4 ≤ p) (y : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    Cost P (fun ω => |X ω (y + m) - X ω y|^p) (K p * Real.sqrt m ^ p) := by
  obtain ⟨_,hi,hb⟩ := h p hp y m hm
  simp only [Real.rpow_natCast] at hi hb
  exact ⟨hi,hb⟩

end SpatialOscillation

end TetrominoDeposition.Cell
