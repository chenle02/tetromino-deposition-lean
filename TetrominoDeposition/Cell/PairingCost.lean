/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.AverageDifference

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

omit [IsProbabilityMeasure P] in
lemma lp_pair {X Y : Ω → ℝ} (hx : MemLp X 2 P) (hy : MemLp Y 2 P) :
    inner ℝ (hx.toLp X) (hy.toLp Y) = pairing P X Y := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hx.coeFn_toLp,hy.coeFn_toLp] with ω h₁ h₂
  rw [Real.inner_apply,h₁,h₂]

omit [IsProbabilityMeasure P] in
lemma lp_square {X : Ω → ℝ} (hx : MemLp X 2 P) :
    ‖hx.toLp X‖^2 = ∫ ω, X ω^2 ∂P := by
  rw [← real_inner_self_eq_norm_sq,lp_pair]
  simp only [pairing,sq]

omit [IsProbabilityMeasure P] in
lemma pairing_bound {X Y : Ω → ℝ} (hx : MemLp X 2 P) (hy : MemLp Y 2 P)
    (he : (∫ ω, X ω^2 ∂P) ≤ x) (hf : (∫ ω, Y ω^2 ∂P) ≤ y) :
    |pairing P X Y|^2 ≤ x*y := by
  rw [← lp_square hx] at he
  rw [← lp_square hy] at hf
  rw [← lp_pair hx hy]
  refine (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul he hf (sq_nonneg _) ((sq_nonneg _).trans he)

end Chord

end TetrominoDeposition.Cell
