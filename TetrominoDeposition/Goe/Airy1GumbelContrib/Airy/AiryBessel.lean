/-
Copyright (c) 2026 Le Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Le Chen
-/
/-
Local port from Le Chen’s airy1-gumbel-lean, 3ede111e78e8b55f663a308de0329c5fede96eae,
contrib/Airy1GumbelContrib/Airy/AiryBessel.lean. Imports adapted to the Lean 4.37.1 module
system. See PORT-NOTES.md and NOTICE.md. Only the three constants at the origin are needed.
-/
module

public import TetrominoDeposition.Goe.Airy1GumbelContrib.Airy.AiryReal
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology
/-! ## Matching constants at the origin via Γ-reflection -/

/-- Euler's reflection formula at `s = 1/3`: `Γ(1/3) Γ(2/3) = 2π/√3`. -/
theorem Real.Gamma_one_third_mul_Gamma_two_thirds :
    Real.Gamma (1/3) * Real.Gamma (2/3) = 2 * Real.pi / Real.sqrt 3 := by
  have h := Real.Gamma_mul_Gamma_one_sub (1/3)
  rw [show (1:ℝ) - 1/3 = 2/3 from by norm_num,
    show Real.pi * (1/3) = Real.pi / 3 from by ring, Real.sin_pi_div_three] at h
  rw [h, div_div_eq_mul_div, mul_comm Real.pi 2]

/-- The value constant `y₀ = Γ(1/3) 3^{-1/6}/2` equals `π · Ai(0)`. -/
theorem airyBesselY0_eq :
    Real.Gamma (1/3) * 3^(-1/6:ℝ) / 2 = Real.pi * airyAiReal 0 := by
  have h3pos : (0:ℝ) < 3 := by norm_num
  rw [airyAiReal_zero, ← mul_div_assoc Real.pi _ _]
  -- goal: Γ(1/3) * 3^(-1/6) / 2 = π * 3^(-2/3) / Γ(2/3)
  rw [div_eq_div_iff (by norm_num : (2:ℝ) ≠ 0)
    (Real.Gamma_pos_of_pos (show (0:ℝ) < 2/3 by norm_num)).ne']
  -- goal: Γ(1/3) * 3^(-1/6) * Γ(2/3) = π * 3^(-2/3) * 2
  rw [show Real.Gamma (1/3) * 3^(-1/6:ℝ) * Real.Gamma (2/3)
      = (Real.Gamma (1/3) * Real.Gamma (2/3)) * 3^(-1/6:ℝ) from by ring,
    Real.Gamma_one_third_mul_Gamma_two_thirds]
  -- goal: (2π/√3) * 3^(-1/6) = π * 3^(-2/3) * 2
  have hmerge : (3:ℝ)^(-(1/2:ℝ)) * 3^(-1/6:ℝ) = 3^(-2/3:ℝ) := by
    rw [← Real.rpow_add h3pos]
    congr 1
    norm_num
  rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg h3pos.le]
  -- goal: 2 * π * 3^(-(1/2)) * 3^(-1/6) = π * 3^(-2/3) * 2
  rw [show 2 * Real.pi * (3:ℝ)^(-(1/2:ℝ)) * 3^(-1/6:ℝ)
      = 2 * Real.pi * ((3:ℝ)^(-(1/2:ℝ)) * 3^(-1/6:ℝ)) from by ring, hmerge]
  ring

/-- The slope constant `y₁ = -3^{1/6} Γ(2/3)/2` equals `π · Ai'(0)`. -/
theorem airyBesselY1_eq :
    -(3^(1/6:ℝ)) * Real.Gamma (2/3) / 2 = Real.pi * deriv airyAiReal 0 := by
  have h3pos : (0:ℝ) < 3 := by norm_num
  have h43 : (3:ℝ)^(-4/3:ℝ) * 3 = 3^(-1/3:ℝ) := by
    rw [show (3:ℝ)^(-4/3:ℝ) * 3 = (3:ℝ)^(-4/3:ℝ) * (3:ℝ)^(1:ℝ) from by rw [Real.rpow_one],
      ← Real.rpow_add h3pos]
    congr 1
    norm_num
  suffices h : (3:ℝ)^(1/6:ℝ) * Real.Gamma (2/3) / 2
      = Real.pi * (3^(-1/3:ℝ) / Real.Gamma (1/3)) by
    rw [deriv_airyAiReal_zero, Real.Gamma_four_thirds, div_div_eq_mul_div, h43,
      neg_mul, neg_div, mul_neg]
    exact congrArg Neg.neg h
  · rw [← mul_div_assoc Real.pi _ _]
    rw [div_eq_div_iff (by norm_num : (2:ℝ) ≠ 0)
      (Real.Gamma_pos_of_pos (show (0:ℝ) < 1/3 by norm_num)).ne']
    -- goal: 3^(1/6) * Γ(2/3) * Γ(1/3) = π * 3^(-1/3) * 2
    rw [show (3:ℝ)^(1/6:ℝ) * Real.Gamma (2/3) * Real.Gamma (1/3)
        = 3^(1/6:ℝ) * (Real.Gamma (1/3) * Real.Gamma (2/3)) from by ring,
      Real.Gamma_one_third_mul_Gamma_two_thirds]
    -- goal: 3^(1/6) * (2π/√3) = π * 3^(-1/3) * 2
    have hmerge : (3:ℝ)^(1/6:ℝ) * 3^(-(1/2:ℝ)) = 3^(-1/3:ℝ) := by
      rw [← Real.rpow_add h3pos]
      congr 1
      norm_num
    rw [Real.sqrt_eq_rpow, div_eq_mul_inv (2 * Real.pi) ((3:ℝ)^(1/2:ℝ)),
      ← Real.rpow_neg h3pos.le]
    -- goal: 3^(1/6) * (2 * π * 3^(-(1/2))) = π * 3^(-1/3) * 2
    rw [show (3:ℝ)^(1/6:ℝ) * (2 * Real.pi * 3^(-(1/2:ℝ)))
        = 2 * Real.pi * ((3:ℝ)^(1/6:ℝ) * 3^(-(1/2:ℝ))) from by ring, hmerge]
    ring
