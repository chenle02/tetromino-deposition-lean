/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.ThresholdGap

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

lemma first_compare (hh : H < z/q) (ω : Ω)
    (hx : rampTail b m z q (F₀ ω) ≠ 0)
    (hi : Integrable (fun v => secondHit b m z q (Y₀ (ω,v))) P)
    (hg : Integrable (fun v => gapHit F₀ Y₀ H (ω,v)) P) :
    1-parentMass P Y₀ b m z q ω ≤ ∫ v, gapHit F₀ Y₀ H (ω,v) ∂P := by
  have he := integral_mono ((integrable_const (1:ℝ)).sub hi) hg (by
    intro v
    simp only [Pi.sub_apply,secondHit]
    split
    · rw [sub_self]
      exact gap_nonneg _ _ _ _
    next h =>
      have hm : (ω,v) ∈ gapEvent F₀ Y₀ H := first_gap hh hx h
      simp [gapHit,hm])
  simp only [Pi.sub_apply] at he
  rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul] at he
  exact he

omit [IsProbabilityMeasure P] in
lemma third_compare (hh : H < z/q) (ω : Ω)
    (hx : fromMedian b m (F₀ ω) ≤ (1-3/q)*z)
    (hi : Integrable (fun v => secondHit b m z q (Y₀ (ω,v))) P)
    (hg : Integrable (fun v => gapHit F₀ Y₀ H (ω,v)) P) :
    parentMass P Y₀ b m z q ω ≤ ∫ v, gapHit F₀ Y₀ H (ω,v) ∂P := by
  apply integral_mono hi hg
  intro v
  simp only [secondHit]
  split
  next h =>
    have hm : (ω,v) ∈ gapEvent F₀ Y₀ H := third_gap hh hx h
    simp [gapHit,hm]
  exact gap_nonneg _ _ _ _

end Chord

end TetrominoDeposition.Cell
