/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.SignedFamily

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
lemma family_estimate (Z : ℕ → ℕ → FilmL ρ) (Y : ℕ → FilmL ρ)
    (hz : ∀ i k r, k ≠ r → inner ℝ (Z i k) (Z i r) = 0)
    (hb : ∀ i < j, ∀ k < n, ‖Z i k‖^2 ≤ B) (he : (∑ i ∈ Finset.range j, ‖Y i‖^2) ≤ C) :
    (across j n fun i k => |inner ℝ (Y i) (Z i k)|)^2 ≤ C*((j:ℝ)*n*B) := by
  let E := fun i => ∑ k ∈ Finset.range n, ‖Z i k‖^2
  have hn : ∀ i, 0 ≤ E i := fun i => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs : (∑ i ∈ Finset.range j, E i) ≤ (j:ℝ)*n*B := by
    have hu : (∑ i ∈ Finset.range j, E i) ≤
        ∑ _i ∈ Finset.range j, ∑ _k ∈ Finset.range n, B :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun k hk =>
        hb i (Finset.mem_range.mp hi) k (Finset.mem_range.mp hk)
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_assoc] using hu
  have hp := show 0 ≤ C from le_trans (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) he
  refine le_trans ?_ (mul_le_mul he hs (Finset.sum_nonneg fun _ _ => hn _) hp)
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => sq_nonneg _)
    (fun i _ => hn i) (fun i _ => family_pair (Z i) n (hz i) (Y i))

end Chord

end TetrominoDeposition.Cell
