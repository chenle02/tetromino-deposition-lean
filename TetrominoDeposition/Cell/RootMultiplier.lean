/-
Le Chen. The score envelope, both scales and truncated moments. Book, Chapter 14. Physical
units at fixed positive α.
-/
module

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

lemma root_multiplier (hf : Controlled F ε) (hr : 1 ≤ r) (hk : 1 ≤ k) :
    k*rootAt F r ≤ rootAt F (k*r) ∧
      rootAt F (k*r) ≤ k^(1/(1-ε))*rootAt F r := by
  obtain ⟨h₁,h₂⟩ := root_exists hf hr
  have hm := one_le_mul_of_one_le_of_one_le hk hr
  obtain ⟨h₃,h₄⟩ := root_exists hf hm
  let u := k^(1/(1-ε))
  have hu : 1 ≤ u ∧ k*u^ε = u := grow_root_factor hf.sublinear hk
  have hp := zero_lt_one.trans_le hm
  have hx := zero_lt_one.trans_le h₁
  have hy := zero_lt_one.trans_le h₃
  constructor
  · refine root_test hf hp (mul_pos (zero_lt_one.trans_le hk) hx) ?_ hy h₄.ge
    have hh := hf.mono _ _ hx (le_mul_of_one_le_left hx.le hk)
    linarith [mul_le_mul_of_nonneg_left hh hp.le,congrArg (fun t => k*t) h₂]
  refine root_test hf hp hy h₄.le (mul_pos (zero_lt_one.trans_le hu.1) hx) ?_
  calc
    _ ≤ k*r*(u^ε*F (rootAt F r)) :=
      mul_le_mul_of_nonneg_left (hf.growth _ _ hx hu.1) hp.le
    _ = k*u^ε*(r*F (rootAt F r)) := by ring
    _ = _ := by rw [hu.2,← h₂]

end Chord

end TetrominoDeposition.Cell
