/-
Le Chen. I6. Adapted from Sh/Lower/VarianceColumn. Physical units for the upright bar.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightLowerTarget
public import TetrominoDeposition.Sh.PathProof
public import TetrominoDeposition.Graphical.Depth
public import TetrominoDeposition.Cell.FixedVarianceSquare

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Sh.Upright.Ties

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

variable {N : Ω → Counts}

/-- Simultaneous conversion on a good realization of the clocks. -/
lemma column_eq {n : Counts} (hn : good n) (t : Time) (i : ℤ) :
    ((flow raise n (fun _ => (1,true)) 0 0 t i : ℕ) : ℝ) =
      4 * score (3/4) n full i (Cell.initialWindow t) .output 0 := by
  rw [(flatColumns _ hn t i).2, ← incoming hn, zero_mul, sub_zero]
  rfl

lemma physical_variance {t : Time} {b : ℝ} (hN : Clocks P N)
    (hF : MemLp (field N t 0 0) 2 P)
    (hb : 0 < b) (hl : b * (t:ℝ)^(1/4:ℝ) ≤ Growth.mad P N t 0) :
    MemLp (height N t) 2 P ∧ 16*b^2 * √(t:ℝ) ≤ variance (height N t) P := by
  have hv : (Growth.mad P N t 0)^2 ≤ variance (field N t 0 0) P :=
    Cell.FixedVariance.dev_sq hF
  have hq : b^2 * √(t:ℝ) ≤ (Growth.mad P N t 0)^2 := by
    have hs := pow_le_pow_left₀ (by positivity) hl 2
    rw [mul_pow, ← Real.rpow_mul_natCast t.coe_nonneg,
      show (1/4:ℝ)*(↑(2:ℕ):ℝ) = 1/2 by norm_num, ← Real.sqrt_eq_rpow] at hs
    exact hs
  have he : height N t =ᵐ[P] fun ω => 4 * field N t 0 0 ω :=
    (depth_and_good hN).2.mono fun _ hn => column_eq hn t 0
  refine ⟨(memLp_congr_ae he).mpr (hF.const_mul 4),?_⟩
  rw [variance_congr he,variance_const_mul]
  linarith only [hq.trans hv]

end TetrominoDeposition.Sh.Upright.Ties
