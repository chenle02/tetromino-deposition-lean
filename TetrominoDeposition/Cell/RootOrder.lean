/-
Le Chen. The score envelope, both scales and truncated moments. Book, Chapter 14. Physical
units at fixed positive α.
-/
module

public import TetrominoDeposition.Cell.ScoreEnvelopeTarget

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

structure Controlled (F : ℝ → ℝ) (ε : ℝ) : Prop where
  sublinear : ε < 1
  lower : ∀ x, 0 < x → 1 ≤ F x
  mono : ∀ x y, 0 < x → x ≤ y → F x ≤ F y
  growth : ∀ x k, 0 < x → 1 ≤ k → F (k*x) ≤ k^ε * F x

lemma grow_root_factor (hε : ε < 1) (hk : 1 ≤ k) :
    let u := k^(1/(1-ε))
    1 ≤ u ∧ k*u^ε = u := by
  intro u
  have he : 0 < 1-ε := by linarith
  have hp := zero_lt_one.trans_le hk
  have hu : 1 ≤ u := Real.one_le_rpow hk (by positivity)
  have heq : u^(1-ε) = k := by
    unfold u
    rw [← Real.rpow_mul hp.le,div_mul_cancel₀ _ he.ne',Real.rpow_one]
  rw [Real.rpow_sub (zero_lt_one.trans_le hu),Real.rpow_one] at heq
  exact ⟨hu,((div_eq_iff (by positivity : u^ε ≠ 0)).mp heq).symm⟩

lemma root_test (hf : Controlled F ε) (hr : 0 < r)
    (_hx : 0 < x) (hl : x ≤ r*F x) (hy : 0 < y) (hu : r*F y ≤ y) :
    x ≤ y := by
  by_contra! h
  let k := x/y
  have hk : 1 < k := (one_lt_div hy).mpr h
  have he : k^ε < k := (Real.rpow_lt_rpow_of_exponent_lt hk hf.sublinear).trans_eq
    (Real.rpow_one _)
  have hd : k*y = x := div_mul_cancel₀ x hy.ne'
  have ha := hf.growth y k hy hk.le
  rw [hd] at ha
  have hm : 0 < k := lt_trans zero_lt_one hk
  linarith [mul_le_mul_of_nonneg_left ha hr.le,
    mul_le_mul_of_nonneg_left hu (Real.rpow_pos_of_pos hm ε).le,
    mul_lt_mul_of_pos_right he hy]

end Chord

end TetrominoDeposition.Cell
