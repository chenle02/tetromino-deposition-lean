/-
Le Chen. Compare the two bounds for one variance, then take square roots.
-/
module

public import TetrominoDeposition.Ring.LinePowers.Target

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring.LinePowers

open Crossover

lemma compare_scales {V W t c C a A : ℝ} (hc : 0 < c) (hC : 0 < C)
    (cmp : bounds c C V W) (pow : bounds a A V t) :
    bounds (a/C) (A/c) W t := by
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hC, mul_comm W C]
    exact pow.1.trans cmp.2
  · rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm W c]
    exact cmp.1.trans pow.2

lemma positive_branch {B t k K : ℝ} (ht : 0 < t) (hb : 0 < B)
    (hk : 0 < k) (hK : 0 < K) (h : bounds k K (B^2) (t^(2/3:ℝ))) :
    bounds (Real.sqrt k) (Real.sqrt K) B (t^(1/3:ℝ)) := by
  have he : t^(2/3:ℝ) = (t^(1/3:ℝ))^2 := by
    rw [sq, ← Real.rpow_add ht]
    norm_num
  have hr := Real.rpow_nonneg ht.le (1/3:ℝ)
  have lo := Real.sqrt_le_sqrt h.1
  have hi := Real.sqrt_le_sqrt h.2
  rw [he, Real.sqrt_mul hk.le, Real.sqrt_sq hr, Real.sqrt_sq hb.le] at lo
  rw [he, Real.sqrt_mul hK.le, Real.sqrt_sq hr, Real.sqrt_sq hb.le] at hi
  exact ⟨lo, hi⟩

lemma widen {x t k K c C : ℝ} (ht : 0 ≤ t) (h : bounds k K x t)
    (lo : c ≤ k) (hi : K ≤ C) : bounds c C x t :=
  ⟨(mul_le_mul_of_nonneg_right lo ht).trans h.1, h.2.trans (mul_le_mul_of_nonneg_right hi ht)⟩

end TetrominoDeposition.Ring.LinePowers
