/-
Le Chen. The score envelope, both scales and truncated moments. Book, Chapter 14. Physical
units at fixed positive α.
-/
module

public import TetrominoDeposition.Cell.EnvelopeDuration
public import TetrominoDeposition.Cell.RootScale

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped Topology

variable {v : ℝ → ℝ} {a s t w x y z r ε δ τ q k c : ℝ} {P : TailParameters}
  {F : ℝ → ℝ}

lemma scale_solution (hP : P.Valid) (hv : ConvexOn ℝ univ v)
    (he : ∀ x, v (-x) = v x) (hw : |w| < a) (hs : 1 ≤ s) (hr : 1 ≤ r) :
    let S := heightScale P v a w s r
    1 ≤ S ∧ S = r*envelope P v a w s S :=
  root_exists (envelope_controlled hP hv he hw hs) hr

lemma height_change (hP : P.Valid) (hv : ConvexOn ℝ univ v)
    (he : ∀ x, v (-x) = v x) (hw : |w| < a) (ht : 1 ≤ t) (hr : 1 ≤ r)
    (hc : 0 < c) (hc' : c ≤ 1) (hs : 1 ≤ c*t) :
    let S := heightScale P v a w
    c^((1:ℝ)/2+P.δ+P.ε)*S t r ≤ S (c*t) r ∧
      S (c*t) r ≤ c^((1:ℝ)/2-P.δ)*S t r := by
  intro S
  obtain ⟨h₁,h₂⟩ := scale_solution hP hv he hw ht hr
  obtain ⟨h₃,h₄⟩ := scale_solution hP hv he hw hs hr
  have hx : 0 < S t r := zero_lt_one.trans_le h₁
  have hy : 0 < S (c*t) r := zero_lt_one.trans_le h₃
  have hp := zero_lt_one.trans_le hr
  have hf := envelope_controlled hP hv he hw hs
  constructor
  · let k := c^((1:ℝ)/2+P.δ+P.ε)
    have hk : c ≤ k := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hc hc' hP.room
    have hg := envelope_drop hP hv he hw ht hx hc hc' (mul_le_mul_of_nonneg_right hk hx.le)
    refine root_test hf hp (mul_pos (hc.trans_le hk) hx) ?_ hy h₄.ge
    change k*S t r ≤ _
    change S t r = r*envelope P v a w t (S t r) at h₂
    exact le_trans (le_of_eq (by rw [mul_left_comm r,← h₂] :
        k*S t r = r*(k*envelope P v a w t (S t r)))) (mul_le_mul_of_nonneg_left hg hp.le)
  let k := c^((1:ℝ)/2-P.δ)
  have hk : k ≤ 1 := Real.rpow_le_one hc.le hc' (by linarith [hP.room,hP.hε])
  have hb : 0 < k*S t r := mul_pos (Real.rpow_pos_of_pos hc _) hx
  have hg := envelope_shrink hP hv he hw ht hc hc' hb (mul_le_of_le_one_left hx.le hk)
  refine root_test hf hp hy h₄.le hb ?_
  refine (mul_le_mul_of_nonneg_left hg hp.le).trans (le_of_eq ?_)
  change S t r = r*envelope P v a w t (S t r) at h₂
  change r*(k*envelope P v a w t (S t r)) = k*S t r
  rw [mul_left_comm,← h₂]

end Chord

end TetrominoDeposition.Cell
