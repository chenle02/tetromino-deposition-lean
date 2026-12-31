/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.TripleRamp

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

lemma triple_gain (hf : RareRamp P F π q S) (hg : RareRamp P G π q S)
    (hu : RareRamp P U π q S) (hR : 1 ≤ R) (hπ : 0 < π) (hq : 100 ≤ q)
    (hS : 0 < S) (hZ : 0 ≤ Z) (hn : NullMeasurableSet E P)
    (he : P.real E ≤ R^(-(10000:ℝ))*π)
    (hs : ∀ ω, ω ∉ E → max (F ω) (G ω)-U ω ≤ Z) :
    (∫ ω, max (F ω) (G ω) ∂P)-(∫ ω, U ω ∂P) ≤
      3*Real.exp 8*π*Z + 75*R^(-(8000:ℝ))*S*π := by
  have hi := hf.thin.square.integrable one_le_two
  have hj := hg.thin.square.integrable one_le_two
  have hk := hu.thin.square.integrable one_le_two
  have hm : Integrable (fun ω => max (F ω) (G ω)) P := hi.sup hj
  have ht : Integrable (totalAbs F G U) P := (hi.abs.add hj.abs).add hk.abs
  let W := rampActive F ∪ rampActive G ∪ rampActive U
  have hw : NullMeasurableSet W P := ((active_null hi.aemeasurable).union
    (active_null hj.aemeasurable)).union (active_null hk.aemeasurable)
  have hw' : Integrable (W.indicator fun _ => Z) P := (integrable_const _).indicator₀ hw
  have h : (∫ ω, max (F ω) (G ω)-U ω ∂P) ≤
      ∫ ω, W.indicator (fun _ => Z) ω+E.indicator (totalAbs F G U) ω ∂P :=
    integral_mono (hm.sub hk) (hw'.add (ht.indicator₀ hn)) (triple_point F G U hZ hs)
  rw [integral_sub hm hk,integral_add hw' (ht.indicator₀ hn),
    integral_indicator₀ hw,integral_indicator₀ hn,setIntegral_const,smul_eq_mul] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_right (triple_support hf hg hu) hZ)
    (total_bound hf.thin hg.thin hu.thin hR hπ hq hS he))

end Chord

end TetrominoDeposition.Cell
