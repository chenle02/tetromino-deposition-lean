/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.FlagErrors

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
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {T t s d l u h : Time} {i j k n : ℕ}
  {a w x y m z q p c A B C S R H Y π D₀ : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}
  {b : Bool} {W L : ℕ} {D : Ω → Counts × Marks}

variable {F₀ : Ω → ℝ} {Y₀ : Ω × Ω → ℝ}

lemma flag_point (hh : H < z/q) (ω : Ω)
    (hi : Integrable (fun v => secondHit b m z q (Y₀ (ω,v))) P)
    (hg : Integrable (fun v => gapHit F₀ Y₀ H (ω,v)) P) :
    (missedFlag P F₀ Y₀ b m z q).indicator (fun _ => (1:ℝ)) ω +
    (falseFlag P F₀ Y₀ b m z q).indicator (fun _ => (1:ℝ)) ω ≤
      2*(∫ v, gapHit F₀ Y₀ H (ω,v) ∂P) := by
  by_cases h : ω ∈ missedFlag P F₀ Y₀ b m z q
  · have hn : ω ∉ falseFlag P F₀ Y₀ b m z q := fun e => zero_ne_one (h.2.symm.trans e.1)
    have ht : parentMass P Y₀ b m z q ω < 1/2 := by
      by_contra! he
      have hx := h.2
      simp only [parentFlag,Function.comp_apply,pickHalf,he,ite_true] at hx
      norm_num at hx
    rw [indicator_of_mem h,indicator_of_notMem hn]
    linarith only [ht,first_compare hh ω h.1 hi hg]
  rw [indicator_of_notMem h]
  by_cases e : ω ∈ falseFlag P F₀ Y₀ b m z q
  · have ht : 1/2 ≤ parentMass P Y₀ b m z q ω := by
      by_contra he
      have hx := e.1
      simp only [parentFlag,Function.comp_apply,pickHalf,he,ite_false] at hx
      norm_num at hx
    rw [indicator_of_mem e]
    linarith only [ht,third_compare hh ω e.2 hi hg]
  rw [indicator_of_notMem e,zero_add]
  exact mul_nonneg (by norm_num) (integral_nonneg fun _ => gap_nonneg _ _ _ _)

end Chord

end TetrominoDeposition.Cell
