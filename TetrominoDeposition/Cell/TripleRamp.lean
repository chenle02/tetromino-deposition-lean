/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.RampPair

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

def totalAbs (F G U : Ω → ℝ) (ω : Ω) := |F ω|+|G ω|+|U ω|

lemma total_bound (hf : Thin P F π q S) (hg : Thin P G π q S)
    (hu : Thin P U π q S) (hR : 1 ≤ R) (hπ : 0 < π) (hq : 100 ≤ q)
    (hS : 0 < S) (he : P.real E ≤ R^(-(10000:ℝ))*π) :
    (∫ ω in E, totalAbs F G U ω ∂P) ≤ 75*R^(-(8000:ℝ))*S*π := by
  have hi := (hf.square.integrable one_le_two).abs.restrict (s:=E)
  have hj := (hg.square.integrable one_le_two).abs.restrict (s:=E)
  have hk := (hu.square.integrable one_le_two).abs.restrict (s:=E)
  unfold totalAbs
  have hij : Integrable (fun ω => |F ω|+|G ω|) (P.restrict E) := hi.add hj
  rw [integral_add hij hk,integral_add hi hj]
  linarith only [hf.first hR hπ hq hS he,hg.first hR hπ hq hS he,hu.first hR hπ hq hS he]

omit [MeasurableSpace Ω] in
lemma triple_point (F G U : Ω → ℝ) (hZ : 0 ≤ Z)
    (hs : ∀ ω, ω ∉ E → max (F ω) (G ω)-U ω ≤ Z) (ω : Ω) :
    max (F ω) (G ω)-U ω ≤
      (rampActive F ∪ rampActive G ∪ rampActive U).indicator (fun _ => Z) ω+
        E.indicator (totalAbs F G U) ω := by
  by_cases h : ω ∈ E
  · rw [indicator_of_mem h]
    refine le_add_of_nonneg_of_le (indicator_nonneg (fun _ _ => hZ) _) ?_
    have h₁ : max (F ω) (G ω) ≤ |F ω|+|G ω| :=
      max_le ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
        ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
    unfold totalAbs
    linarith only [h₁,neg_le_abs (U ω)]
  rw [indicator_of_notMem h,add_zero]
  by_cases h' : ω ∈ rampActive F ∪ rampActive G ∪ rampActive U
  · rw [indicator_of_mem h']
    exact hs ω h
  rw [indicator_of_notMem h']
  simp only [mem_union,rampActive,mem_ofPred_eq,not_or,not_ne_iff] at h'
  simp [h'.1.1,h'.1.2,h'.2]

end Chord

end TetrominoDeposition.Cell
