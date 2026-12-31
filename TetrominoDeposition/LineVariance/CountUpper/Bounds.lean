/-
Le Chen. T:line-variance. Fixed-count variance and change of the mean. Book, Chapter 12.
-/
module

public import TetrominoDeposition.LineVariance.CountUpper.Slope
public import TetrominoDeposition.LineVariance.CountUpper.Squares

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory

namespace TetrominoDeposition.LineVariance

open Graphical TetrominoDeposition.Ring

namespace B4

lemma vertical (hd : ExcessDriftBound) (hq : ReverseSquareBound) : VerticalCountBound := by
  intro L _ hL μ _ hp n
  have hz (i : ℕ) : excessDrift L μ i = 0 := by
    obtain ⟨lo, hi⟩ := hd L hL μ i
    exact le_antisymm (by simpa [hp] using hi) lo
  refine ⟨hz n, (le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos L))).mpr ?_⟩
  obtain ⟨hv, hs⟩ := hq L hL μ n
  rw [hz, zero_mul, add_zero] at hs
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg L)).trans hs

/-- In the product with the drift use the average slope bound 68, retaining
the cancellation of √p even when p is arbitrarily small. -/
lemma product_bound {r u S t : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (ht : 0 ≤ t)
    (hu : 0 ≤ u) (hup : u ≤ 1376 * r) (hS : S ≤ 68 * t / r) :
    u * (4 * t + 5 / 2 * S) ≤ 239424 * t := by
  calc
    _ ≤ u * (4 * t + 5 / 2 * (68 * t / r)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hS]) hu
    _ ≤ 1376 * r * (4 * t + 5 / 2 * (68 * t / r)) :=
      mul_le_mul_of_nonneg_right hup (by positivity)
    _ = 1376 * (4 * r + 170) * t := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hr1]) ht

lemma variance_upper (hj : JarBounds) (hd : ExcessDriftBound) (hs : SlopeSumBound)
    (hq : ReverseSquareBound) (hv : VerticalCountBound) : CountVarianceUpper := by
  intro L _ hL μ _ n
  obtain ⟨hp, hp1, _, hν, _⟩ := hj μ
  have ht : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hνn := mul_le_mul_of_nonneg_right hν ht
  rcases hp.eq_or_lt with he | hp'
  · exact (hv L hL μ he.symm n).2.trans
      (div_le_div_of_nonneg_right (by linarith only [hνn, ht]) (Nat.cast_nonneg L))
  obtain ⟨hlo, hhi⟩ := hd L hL μ (n - 1)
  have hprod := product_bound (Real.sqrt_pos.mpr hp')
    (by simpa using Real.sqrt_le_sqrt hp1) ht hlo hhi (hs L hL μ hp' n)
  obtain ⟨hvar, hsum⟩ := hq L hL μ n
  apply (le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos L))).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hvar (Nat.cast_nonneg L)).trans
    (hsum.trans (by linarith only [hprod, hνn]))

lemma mean_step (hj : JarBounds) (hd : ExcessDriftBound) : CountMeanStep := by
  intro L _ hL μ _ n
  obtain ⟨_, hp, hν, hν4, _⟩ := hj μ
  have hs : Real.sqrt (interactionMass μ) ≤ 1 := by simpa using Real.sqrt_le_sqrt hp
  obtain ⟨lo, hi⟩ := hd L hL μ n
  unfold excessDrift at lo hi
  have hl : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  rw [le_div_iff₀ hl, mul_comm, ← abs_of_pos hl, ← abs_mul]
  exact abs_le.mpr ⟨by linarith only [lo, hν], by linarith only [hi, hν4, hs]⟩

end B4

/-- B4 with the exact inputs specified by the target. -/
theorem countUpperSupply : CountUpperSupply := by
  intro g hv hb hs
  have s := B4.slope hv hs
  have d := B4.drift hb s
  have q := B4.squares g hb
  have v := B4.vertical d q
  exact ⟨s, d, q, v, B4.variance_upper hb.jar d hs q v, B4.mean_step hb.jar d⟩

end TetrominoDeposition.LineVariance
