/-
Le Chen. Spatial oscillations on the integer line. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.SpatialOscillationCost

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical Endgame Gaussian

namespace SpatialOscillation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : Ω → Profile ℝ} {K : ℕ → ℝ} {p : ℕ}

lemma compare_power {x s q : ℝ} (hx : 0 ≤ x) (hs : 0 < s) (hq : 1 ≤ q)
    (hp : q ≤ p) : |x|^q ≤ s^q + (s^q / s^p) * x^p := by
  rw [abs_of_nonneg hx]
  rcases le_total x s with h | h
  · exact (Real.rpow_le_rpow hx h (zero_le_one.trans hq)).trans
      (le_add_of_nonneg_right (by positivity))
  refine le_add_of_nonneg_of_le (by positivity) ?_
  have h' := Real.rpow_le_rpow_of_exponent_le ((le_div_iff₀ hs).mpr (by simpa using h)) hp
  rw [Real.div_rpow hx hs.le, Real.rpow_natCast, div_pow] at h'
  have hh := (div_le_iff₀ (Real.rpow_pos_of_pos hs q)).mp h'
  convert hh using 1
  ring

lemma lower_order [IsProbabilityMeasure P] {f : Ω → ℝ} {s q A : ℝ}
    (hf : AEMeasurable f P) (h₀ : ∀ ω, 0 ≤ f ω)
    (hs : 0 < s) (hq : 1 ≤ q) (hp : q ≤ p)
    (hc : Cost P (fun ω => f ω^p) (A * s^p)) :
    Moment P f q (1+A) s := by
  have hconst : Cost P (fun _ => s^q) (s^q) :=
    ⟨integrable_const _, by simp⟩
  have hg := hconst.add (hc.scale (by positivity : 0 ≤ s^q / s^p))
  have hm : AEMeasurable (fun ω => |f ω|^q) P := by fun_prop
  have hB : s^q + s^q / s^p * (A * s^p) ≤ (1+A) * s^q := by
    apply le_of_eq
    field_simp
  have hh := hg.of_le hm (fun ω => by positivity)
    (fun ω => compare_power (h₀ ω) hs hq hp) hB
  exact ⟨hf, hh.int, hh.bound⟩

end SpatialOscillation

end TetrominoDeposition.Cell
