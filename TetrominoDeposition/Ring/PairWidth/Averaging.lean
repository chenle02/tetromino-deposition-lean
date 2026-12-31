/-
Le Chen. Average a nonnegative array with a lower bound on distant pairs. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.PairWidth.Count

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring.PairWidth

variable {L : ℕ} [NeZero L]

/-- A lower bound d on at least a quarter of all ordered pairs gives
d/8 after dividing by twice the number of pairs. -/
lemma average (hL : 6 ≤ L) (f : ZMod L → ZMod L → ℝ) (hf : ∀ x y, 0 ≤ f x y)
    {d : ℝ} (hd : 0 ≤ d) (h : ∀ x y, L ≤ 3 * cycleDist x y → d ≤ f x y) :
    d / 8 ≤ (∑ x, ∑ y, f x y) / (2 * (L : ℝ)^2) := by
  let S := fun x : ZMod L => Finset.univ.filter fun y => L ≤ 3 * cycleDist x y
  have hs (x : ZMod L) : ((S x).card : ℝ) * d ≤ ∑ y, f x y := by
    calc
      _ = ∑ _y ∈ S x, d := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ S x, f x y :=
        Finset.sum_le_sum fun y hy => h x y (Finset.mem_filter.mp hy).2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun y _ _ => hf x y
  have hb : (L : ℝ)^2 ≤ 4 * ∑ x, ((S x).card : ℝ) := by
    exact_mod_cast count hL
  have ht := Finset.sum_le_sum (s := Finset.univ) fun x _ => hs x
  rw [← Finset.sum_mul] at ht
  have hpos : 0 < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  apply (le_div_iff₀ (by positivity : 0 < 2 * (L : ℝ)^2)).mpr
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_right hb hd]) ht

end TetrominoDeposition.Ring.PairWidth
