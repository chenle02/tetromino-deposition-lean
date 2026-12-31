/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.PairingCost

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

lemma across_bound {f : ℕ → ℕ → ℝ} (hf : ∀ i < j, ∀ k < n, f i k ≤ C) :
    across j n f ≤ (j:ℝ)*n*C := by
  have he : across j n f ≤ ∑ _i ∈ Finset.range j, ∑ _k ∈ Finset.range n, C :=
    Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun k hk =>
      hf i (Finset.mem_range.mp hi) k (Finset.mem_range.mp hk)
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_assoc] using he

lemma across_average {f : ℕ → ℕ → ℝ} {g : ℤ → ℕ → ℕ → ℝ}
    (hf : ∀ i < j, ∀ k < n,
      f i k = (∑ a ∈ shifts L, g a i k)/((shifts L).card:ℝ))
    (hg : ∀ a ∈ shifts L, across j n (fun i k => |g a i k|) ≤ C) :
    across j n (fun i k => |f i k|) ≤ C := by
  have hp := shifts_pos L
  have he : across j n (fun i k => |f i k|) ≤
      ∑ i ∈ Finset.range j, ∑ k ∈ Finset.range n,
        (∑ a ∈ shifts L, |g a i k|)/((shifts L).card:ℝ) := by
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun k hk => ?_
    dsimp only
    rw [hf i (Finset.mem_range.mp hi) k (Finset.mem_range.mp hk),abs_div,abs_of_pos hp]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hp.le
  refine he.trans ?_
  simp_rw [← Finset.sum_div]
  rw [div_le_iff₀ hp]
  simp_rw [Finset.sum_comm (s:=Finset.range n) (t:=shifts L)]
  rw [Finset.sum_comm]
  simpa only [across,Finset.sum_const,nsmul_eq_mul,mul_comm C] using Finset.sum_le_sum hg

end Chord

end TetrominoDeposition.Cell
