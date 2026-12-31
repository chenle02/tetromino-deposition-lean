/-
Le Chen. The common speed on the line, its mean formula and its response to tilt. Book,
Chapter 4.
-/
module

public import TetrominoDeposition.Cell.EndUnion

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped Topology

lemma simple_decay {c : ℝ} (hc : 0 < c) (C : ℝ) :
    Tendsto (fun m : ℕ => C * Real.exp (-c*m)) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hc)
  simpa only [comp_def,neg_mul,mul_zero] using h.const_mul C

lemma end_decay {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (A C : ℝ)
    (K : ℕ) (hk : 24 * Real.exp 1 < K) :
    Tendsto (fun m : ℕ => A * Real.exp (-c*m) +
      Real.exp (-((K:ℝ)-24*Real.exp 1)*m) +
      (2*(4*K*m:ℝ)+1) * (C * Real.exp (-d*m))) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 d hd).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have he := ((simple_decay hc A).add (simple_decay (sub_pos.mpr hk) 1)).add
    ((h.const_mul (8*K*C)).add (simple_decay hd C))
  simp only [mul_zero,add_zero] at he
  refine he.congr' (Eventually.of_forall fun m => ?_)
  simp only [comp_apply,Real.rpow_one]
  ring

end TetrominoDeposition.Cell
