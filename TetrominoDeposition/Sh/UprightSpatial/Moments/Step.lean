/-
Le Chen. I8b. Book, Chapter 20. Adapted from SQ1 Q9, Sh/Spatial/Step.lean.
-/
module

public import TetrominoDeposition.Sh.UprightSpatial.Moments.Parts

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.UprightSpatial.Moments

open Graphical Upright
open Cell (initialWindow)
open Speed

universe u

def FlatBound (C : ℝ → ℝ) : Prop :=
  ∀ q : ℝ, 1 ≤ q → ∀ n : ℕ, 1 ≤ n →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t : Time, 0 < t →
      let X := fun ω => field N t 0 n ω - field N t 0 0 ω
      MemLp X (ENNReal.ofReal q) P ∧ lpNorm X (ENNReal.ofReal q) P ≤ C q * √(n : ℝ)

def ProfileBound (c : ℝ) (C : ℝ → ℝ) : Prop :=
  ∀ ν : Measure (Profile ℝ), Equilibrium.Attains.{u} 0 ν → Tilts.CommonPast.{u} 0 ν →
    ∀ q : ℝ, 1 ≤ q → ∀ n : ℕ, 1 ≤ n →
      let Y := fun p : Profile ℝ => p n
      let m := ∫ p, |Y p| ∂ν
      let L := lpNorm Y (ENNReal.ofReal q) ν
      MemLp Y (ENNReal.ofReal q) ν ∧ c * √(n : ℝ) ≤ m ∧ m ≤ L ∧ L ≤ C q * √(n : ℝ)

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

omit [IsProbabilityMeasure P] in
lemma sqrt_second {X : Ω → ℝ} (hm : MemLp X 2 P) :
    √(∫ ω, X ω ^ 2 ∂P) = lpNorm X 2 P := by
  rw [Real.sqrt_eq_rpow, lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
    hm.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat,Real.norm_eq_abs,Real.rpow_two,sq_abs,one_div]

lemma flat_score (hm : ScoreMaxima) {n : Counts} (hn : good n) (t : Time) (i : ℤ) :
    xi (3/4) n t 0 i = BarTest.free n t i := by
  simpa only [xi,BarTest.free,initialWindow,zero_mul,sub_zero] using
    (hm (3/4) (by constructor <;> norm_num) n hn full i (initialWindow t) 0).1

end TetrominoDeposition.Sh.UprightSpatial.Moments
