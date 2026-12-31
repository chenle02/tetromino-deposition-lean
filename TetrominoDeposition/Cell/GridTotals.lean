/-
Le Chen. Ranges on a regular partition of a maximizing path. Book, Chapter 14. Fixed positive
fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.GridChain

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C L R ν Z A U Y : ℝ}

variable {m : Marks} {i j : ℕ} {f : Finset ℝ} {X₀ K : ℝ}
  {sites gains : ℕ → ℤ} {rad err : ℕ → ℝ} {U₀ : ℕ → Set ℝ}

lemma sum_piece_errors (ho : optimalPieces n m b (gridTime s j) s j sites gains)
    (hl : ((gridTime s j):ℝ)*v b ≤
      lineScore n m 0 (initialWindow (gridTime s j)) .output b+j*E) :
    (∑ i ∈ Finset.range j, pieceError v b E s (sites i) (sites (i+1)) (gains i)) ≤ 3*j*E := by
  simp only [pieceError,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,ho.2.2]
  have he : ((gridTime s j):ℝ) = (j:ℝ)*s := by simp [gridTime]
  rw [he] at hl
  linarith only [hl]

lemma sum_piece_radii (hW : 1 ≤ D) (hh : 0 < h) (he : h ≤ E)
    (ht : (∑ i ∈ Finset.range j, err i) ≤ 3*j*E) :
    (∑ i ∈ Finset.range j, rangeRadius D (err i) h) ≤ 8*j*(E/h)*D := by
  have h₁ := div_le_div_of_nonneg_right ht hh.le
  have h₂ : 1 ≤ E/h := (one_le_div hh).mpr he
  have h₃ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) j)
  have h₄ := mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg (α:=ℝ) j)
  simp only [rangeRadius,Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,← Finset.sum_div,← Finset.mul_sum]
  have h₅ : (∑ i ∈ Finset.range j, err i)/h ≤ 3*j*(E/h) := by
    rw [← mul_div_assoc]
    exact h₁
  rw [mul_div_assoc 2]
  linarith only [h₄,mul_le_mul_of_nonneg_right h₃ (zero_le_one.trans hW),
    mul_le_mul_of_nonneg_right h₅ (zero_le_one.trans hW)]

lemma total_diameters (hW : 0 < D) (hh : 0 < h) (hB : 1 ≤ B)
    (he : E ≤ 2*B*h)
    (ht : (∑ i ∈ Finset.range j, rad i) ≤ 8*j*(E/h)*D) :
    (∑ i ∈ Finset.range j, (1+2*rad i/D)) ≤ 33*B*j := by
  have h₁ := (div_le_iff₀ hh).mpr he
  have h₂ := (div_le_iff₀ hW).mpr ht
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    ← Finset.sum_div,← Finset.mul_sum]
  rw [mul_div_assoc]
  have hj := Nat.cast_nonneg (α:=ℝ) j
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ hj,mul_le_mul_of_nonneg_left hB hj]

end Chord

end TetrominoDeposition.Cell
