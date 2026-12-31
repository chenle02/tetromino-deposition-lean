/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.AcrossCost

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

lemma translation_price (ha : 1 ≤ A) (hd : 0 < D₀) (hπ : 0 < π)
    (hb : (j:ℝ)*n*B^2 ≤ 4*A^4*S^2)
    (hx : x^2 ≤ D₀*A^(-(590:ℝ))*S^2*π*((j:ℝ)*n*(D₀*π*B^2))) :
    x ≤ 8*D₀*A^(-(290:ℝ))*S^2*π := by
  have hp : 0 < A := by linarith
  have he : A^(-(590:ℝ))*A^4 ≤ A^(2*(-290:ℝ)) := by
    rw [← Real.rpow_natCast A 4,← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le ha (by norm_num)
  apply clip_price hp hd hπ
  refine hx.trans ?_
  calc
    _ = (D₀*S^2*π)*(D₀*π)*A^(-(590:ℝ))*((j:ℝ)*n*B^2) := by ring
    _ ≤ (D₀*S^2*π)*(D₀*π)*A^(-(590:ℝ))*(4*A^4*S^2) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = D₀*S^2*π*(4*D₀*(A^(-(590:ℝ))*A^4)*S^2*π) := by ring
    _ ≤ _ := by gcongr; norm_num

end Chord

end TetrominoDeposition.Cell
