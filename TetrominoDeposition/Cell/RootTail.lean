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

lemma root_tail (hf : Controlled F ε) (hr : 1 ≤ r) (hk : 1 ≤ k) (hq : 0 < q) :
    (F (k*rootAt F r)/(k*rootAt F r))^q ≤ r^(-q)*k^(-q*(1-ε)) := by
  obtain ⟨h₁,h₂⟩ := root_exists hf hr
  have hx := zero_lt_one.trans_le h₁
  have hp := zero_lt_one.trans_le hr
  have hl := zero_lt_one.trans_le hk
  have hu : F (k*rootAt F r)/(k*rootAt F r) ≤ r⁻¹*k^(ε-1) := by
    rw [div_le_iff₀ (mul_pos hl hx),Real.rpow_sub hl,Real.rpow_one]
    refine (hf.growth _ _ hx hk).trans (le_of_eq ?_)
    have he : r⁻¹*rootAt F r = F (rootAt F r) := by
      conv_lhs => rw [h₂]
      rw [inv_mul_cancel_left₀ hp.ne']
    calc
      _ = k^ε*(r⁻¹*rootAt F r) := by rw [he]
      _ = _ := by field_simp
  have hn := zero_lt_one.trans_le (hf.lower _ (mul_pos hl hx))
  refine (Real.rpow_le_rpow (by positivity) hu hq.le).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity),Real.inv_rpow hp.le,Real.rpow_neg hp.le,
    ← Real.rpow_mul hl.le,show (ε-1)*q = -q*(1-ε) by ring]

end Chord

end TetrominoDeposition.Cell
