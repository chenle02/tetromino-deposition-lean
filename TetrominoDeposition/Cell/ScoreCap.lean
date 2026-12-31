/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.RampChoice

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

lemma raised_cap (hR : 1 ≤ R) (hπ : 0 < π) (hA : 1 ≤ A) (hd : D ≤ A)
    (hY : 0 < Y) (hu : P.real {ω | D*A*Y < |F ω-U ω|} ≤ R^(-(11000:ℝ))*π) :
    P.real {ω | A^2*Y < |F ω-U ω|} ≤ R^(-(10000:ℝ))*π := by
  have ha := zero_lt_one.trans_le hA
  have hh : D*A*Y ≤ A^2*Y := by rw [sq]; gcongr
  exact (measureReal_mono (fun _ h => hh.trans_lt h)).trans (hu.trans
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hR
      (by norm_num)) hπ.le))

lemma Selection.change (hs : Selection P F b m z q r S)
    (he : IdentDistrib U F P P) (hR : 1 ≤ R)
    (hZ : S ≤ R*Z) (hD : 1 ≤ D)
    (hu : P.real {ω | Z < |F ω-U ω|} ≤ R^(-(10000:ℝ))*r^(-q)) :
    changeRamp P F (rampTail b m z q ∘ F) U (rampTail b m z q ∘ U)
      Z R (r^(-q)) (rampCost D) S := by
  have hh := hs.escaped he hR hu
  obtain ⟨hc,hc',_⟩ := ramp_cost hD
  refine ⟨?_,excess_more hh hc hR hs.price hs.scale,
    full_difference hs.own (hs.rare he) hR hs.price hs.scale hZ hh hc'⟩
  have h₁ : F-U = (fun ω => F ω-m)-(fun ω => U ω-m) := by
    ext ω
    simp only [Pi.sub_apply,sub_sub_sub_cancel_right]
  rw [h₁]
  apply difference_excess hs.source.thin (hs.source.copy he).thin
    hR hs.price hs.order hs.scale hc
  rw [← h₁]
  exact hu

end Chord

end TetrominoDeposition.Cell
