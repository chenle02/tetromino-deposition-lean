/-
Le Chen. Variance contributions under subdivision of a time interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.CountTransport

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
  {a w x y z p c A C S Y π : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}

variable {J : Ω → Film} {D : Ω → Catalogue} {B : Catalogue → ℝ} {X : FilmL ρ}
  {L : Film × Film → Film} {Z : Ω × Ω → ℝ}

variable (hc : MarkedClocks α ρ frames flags)

lemma calibrated_price (ht : 0 < T) (hj : (j:Time)*s = T) (hc : 0 ≤ C)
    (hp : 0 ≤ π) (hy : 0 ≤ Y) (he : Y ≤ 2*Real.sqrt ((s:ℝ)/T)*S) (A : ℝ) :
    (j:ℝ)*C*π*(A^2*Y)^2 ≤ 4*C*A^4*π*S^2 := by
  have ht' : 0 < (T:ℝ) := by exact_mod_cast ht
  have hs := ratio_root ht' hj
  calc
    _ ≤ (j:ℝ)*C*π*(A^2*(2*Real.sqrt ((s:ℝ)/T)*S))^2 := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left he (sq_nonneg A)) 2) (by positivity)
    _ = 4*C*A^4*π*S^2*((j:ℝ)*Real.sqrt ((s:ℝ)/T)*Real.sqrt ((s:ℝ)/T)) := by ring
    _ = _ := by rw [hs,mul_one]

include hc in
lemma RecordModel.upper (hp : RecordModel P ρ J D B X)
    (hC : 0 ≤ C) (hπ : 0 ≤ π)
    (he : ∀ i < j, freshEnergy P D B ((i:Time)*s) s ≤ C*π*(A^2*Y)^2) :
    pieceEnergy P D B s j ≤ (j:ℝ)*C*π*(A^2*Y)^2 := by
  have hi := Finset.sum_le_sum (s:=Finset.range j)
    (fun i hi => he i (Finset.mem_range.mp hi))
  rw [← hp.fresh_sum hc,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hi
  linarith only [hi,show 0 ≤ (j:ℝ)*C*π*(A^2*Y)^2 by positivity]

end Chord

end TetrominoDeposition.Cell
