/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.CenterFamily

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

omit [IsProbabilityMeasure ρ] in
lemma family_square (Z : ℕ → FilmL ρ) (n : ℕ)
    (hz : ∀ k j, k ≠ j → inner ℝ (Z k) (Z j) = 0) :
    ‖∑ k ∈ Finset.range n, Z k‖^2 = ∑ k ∈ Finset.range n, ‖Z k‖^2 := by
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [inner_sum,Finset.sum_eq_single_of_mem k hk _,real_inner_self_eq_norm_sq]
  exact fun j _ hj => hz k j hj.symm

omit [IsProbabilityMeasure ρ] in
lemma family_pair (Z : ℕ → FilmL ρ) (n : ℕ)
    (hz : ∀ k j, k ≠ j → inner ℝ (Z k) (Z j) = 0) (Y : FilmL ρ) :
    (∑ k ∈ Finset.range n, |inner ℝ Y (Z k)|)^2 ≤
      ‖Y‖^2*(∑ k ∈ Finset.range n, ‖Z k‖^2) := by
  let V := fun k => if 0 ≤ inner ℝ Y (Z k) then Z k else -Z k
  have hv : ∀ k j, k ≠ j → inner ℝ (V k) (V j) = 0 := by
    intro k j h
    unfold V
    split_ifs <;> simp [inner_neg_left,inner_neg_right,hz k j h]
  have hn : ∀ k, ‖V k‖ = ‖Z k‖ := fun k => by unfold V; split <;> simp
  have he : ∀ k, |inner ℝ Y (Z k)| = inner ℝ Y (V k) := by
    intro k
    unfold V
    split
    · exact abs_of_nonneg ‹_›
    next h => rw [inner_neg_right,abs_of_neg (lt_of_not_ge h)]
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm Y
    (∑ k ∈ Finset.range n, V k)) 2
  rw [sq_abs,mul_pow,family_square V n hv,inner_sum] at h
  simpa only [he,hn] using h

end Chord

end TetrominoDeposition.Cell
