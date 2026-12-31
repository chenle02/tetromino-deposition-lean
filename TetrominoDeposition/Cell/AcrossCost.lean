/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.AcrossAverage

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

lemma clip_price (hr : 0 < R) (hd : 0 < D₀) (hπ : 0 < π)
    (hv : x^2 ≤ D₀*S^2*π*(64*D₀*R^(2*y)*S^2*π)) :
    x ≤ 8*D₀*R^y*S^2*π := by
  apply le_of_sq_le_sq _ (by positivity)
  refine hv.trans_eq ?_
  rw [mul_comm (2:ℝ) y,Real.rpow_mul hr.le,Real.rpow_two]
  ring

lemma sum_clip_price {f : ℕ → ℕ → ℝ} (hr : 0 < R) (hd : 0 < D₀)
    (hπ : 0 < π) (hn : (j:ℝ)*n ≤ R)
    (hv : ∀ i < j, ∀ k < n, f i k ^2 ≤ D₀*S^2*π*(64*D₀*R^(2*y)*S^2*π)) :
    across j n f ≤ 8*D₀*R^(1+y)*S^2*π := by
  refine (across_bound (fun i hi k hk => clip_price hr hd hπ (hv i hi k hk))).trans ?_
  refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans_eq ?_
  rw [Real.rpow_add hr,Real.rpow_one]
  ring

lemma enlarge_clip (hr : 0 < R) (hπ : 0 < π)
    (hy : x ≤ y) (w : ℝ) :
    x*R^w*S^2*π ≤ y*R^w*S^2*π := by
  gcongr

end Chord

end TetrominoDeposition.Cell
