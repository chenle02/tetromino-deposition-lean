/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.RampCost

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

lemma full_difference (hf : RareRamp P F π q S) (hg : RareRamp P G π q S)
    (hR : 1 ≤ R) (hπ : 0 < π) (hS : 0 < S) (hZ : S ≤ R*Z)
    (hu : excessMoments P (F-G) Z R π 48 S) (hC : 2*Real.exp 8+48 ≤ C) :
    (∫ ω, (F ω-G ω)^2 ∂P) ≤ C*π*Z^2 := by
  have h := cap_support (hf.thin.square.sub hg.thin.square)
    ((active_null hf.thin.square.aemeasurable).union (active_null hg.thin.square.aemeasurable))
    (fun ω hω => by
      have h₁ : F ω = 0 := not_ne_iff.mp (fun h => hω (Or.inl h))
      have h₂ : G ω = 0 := not_ne_iff.mp (fun h => hω (Or.inr h))
      rw [Pi.sub_apply,h₁,h₂,sub_zero]) Z
  have hh := (measureReal_union_le (μ:=P) (rampActive F) (rampActive G)).trans
    (add_le_add hf.support hg.support)
  have hh' := (tiny_damp hR hS hZ).2
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_right hh (sq_nonneg Z))
    hu.2.1).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hh' hπ.le,
    mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ π*Z^2)]

omit [IsProbabilityMeasure P] in
lemma excess_more (hu : excessMoments P F Z R π 48 S) (hC : 48 ≤ C)
    (hR : 1 ≤ R) (hπ : 0 < π) (hS : 0 < S) :
    excessMoments P F Z R π C S := by
  have hp := zero_lt_one.trans_le hR
  exact ⟨hu.1,hu.2.1.trans (by gcongr),hu.2.2.trans (by gcongr)⟩

end Chord

end TetrominoDeposition.Cell
