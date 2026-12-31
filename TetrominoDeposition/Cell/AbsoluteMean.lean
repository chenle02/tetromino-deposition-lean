/-
Le Chen. Concatenation and the lower speed estimate on the integer line. Book, Chapter 4.
-/module

public import TetrominoDeposition.Cell.ProductTail
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → ℝ} {m : ℕ} {F : Ω → Gains m} {a θ : ℝ}

lemma lower_error (hi : Integrable Z P) (hn : 0 ≤ᵐ[P] Z)
    {v η a : ℝ} (hv : 0 ≤ v) (hη : 0 ≤ η) (hm : (∫ ω, Z ω ∂P) ≤ v+a) :
    (∫ ω, |Z ω - v| ∂P) ≤ a + 2*η + P.real {ω | Z ω < v-η} * (2*v) := by
  let E := {ω | Z ω < v-η}
  have he : NullMeasurableSet E P := nullMeasurableSet_lt hi.aemeasurable aemeasurable_const
  have hi' : Integrable (E.indicator fun _ => 2*v) P := (integrable_const _).indicator₀ he
  have hs : Integrable (fun ω => Z ω - v) P := hi.sub (integrable_const v)
  have hg : Integrable (fun ω => Z ω - v + 2*η) P := hs.add (integrable_const _)
  have h : (∫ ω, |Z ω - v| ∂P) ≤
      ∫ ω, Z ω - v + 2*η + E.indicator (fun _ => 2*v) ω ∂P := by
    refine integral_mono_ae (hi.sub (integrable_const v)).abs (hg.add hi') ?_
    filter_upwards [hn] with ω hω
    change 0 ≤ Z ω at hω
    by_cases h : ω ∈ E
    · rw [indicator_of_mem h]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · rw [indicator_of_notMem h]
      have h' : v-η ≤ Z ω := le_of_not_gt h
      exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [integral_add hg hi',integral_add hs (integrable_const (2*η)),
    integral_sub hi (integrable_const v),integral_const,integral_const,probReal_univ,
    one_smul,one_smul,integral_indicator₀ he,setIntegral_const,smul_eq_mul] at h
  exact h.trans (add_le_add_left (add_le_add_left (by linarith) _) _)

end TetrominoDeposition.Cell
