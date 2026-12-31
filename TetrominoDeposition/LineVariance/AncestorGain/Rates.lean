/-
Le Chen. L:jar-price, T:line-variance. Uniform lower bounds for the two insertion
factors, Chapter 13. A wait forces the rule exponent to be two on positive mass.
-/
module

public import TetrominoDeposition.LineVariance.AncestorGain.PriceTarget
public import TetrominoDeposition.Cell.GridLog
public import TetrominoDeposition.Cell.EqualSlices

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.LineVariance.AncestorGain

open Graphical EveryJar SelectedSpacing
open Cell.Competition (sliceWidth slice_log slice_width)

universe u

def coefficient (D : ℝ) : ℝ := Real.exp (-1) / (4 * (D + 2)^2)

lemma coefficient_pos {D : ℝ} (hd : 0 < D) : 0 < coefficient D := by
  unfold coefficient
  positivity

def rate (D : ℝ) (μ : Measure Mark) (T : Time) :=
  coefficient D * leastMass μ / Real.log (2 + (T : ℝ)) ^ logPower μ

variable {D : ℝ} {μ : Measure Mark} {T : Time} {k : ℕ} {g : Mark}

lemma rate_nonneg (hd : 0 < D) (hp : JarParameters μ) (hT : 2 ≤ T) :
    0 ≤ rate D μ T := by
  have hl := slice_log (x := (T:ℝ)) (by exact_mod_cast hT)
  have hx : 0 ≤ Real.log (2 + (T:ℝ)) := zero_le_one.trans hl
  exact div_nonneg (mul_nonneg (coefficient_pos hd).le hp.least.1.1.le) (pow_nonneg hx _)

lemma compare_factor (hp : JarParameters μ) (hT : 2 ≤ T)
    (hg : 0 < μ.real {g}) {w z : ℝ} (hw : 1/4 ≤ w) (hz : 0 < z)
    (hb : z ≤ (D+2)^2 * Real.log (2 + (T:ℝ)) ^ logPower μ) :
    rate D μ T ≤ Real.exp (-(sliceWidth T : ℝ)) * w * μ.real {g} / z := by
  have hi : (sliceWidth T : ℝ) ≤ 1 := by exact_mod_cast (slice_width hT).2
  have he := Real.exp_le_exp.mpr (neg_le_neg hi)
  have hm := hp.least.2 ⟨hg,g,rfl⟩
  have hn := hp.least.1.1
  calc
    rate D μ T = Real.exp (-1) * (1/4) * leastMass μ /
        ((D+2)^2 * Real.log (2 + (T:ℝ)) ^ logPower μ) := by
      unfold rate coefficient
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ _ := by gcongr

lemma one_lower (hd : 0 < D) (hp : JarParameters μ) (hT : 2 ≤ T)
    (hg : 0 < μ.real {g}) (hk : (k:ℝ) ≤ D * Real.log (2 + (T:ℝ))) :
    rate D μ T ≤ oneFactor μ (sliceWidth T) k g := by
  have hl := slice_log (x := (T:ℝ)) (by exact_mod_cast hT)
  have hl' : 0 ≤ Real.log (2 + (T:ℝ)) := zero_le_one.trans hl
  refine compare_factor hp hT hg (by linarith [(slice_width hT).1]) (by positivity) ?_
  have hk' : 1 ≤ logPower μ := by unfold logPower; split <;> decide
  calc
    (k:ℝ) + 1 ≤ (D+2) * Real.log (2 + (T:ℝ)) := by linarith
    _ ≤ _ := mul_le_mul (by nlinarith) (le_self_pow₀ hl (by omega)) hl' (sq_nonneg _)

lemma two_lower (hp : JarParameters μ) (hT : 2 ≤ T)
    (hg : 0 < μ.real {g}) (he : g.2 = true)
    (hk : (k:ℝ) ≤ D * Real.log (2 + (T:ℝ))) :
    rate D μ T ≤ twoFactor μ (sliceWidth T) k g := by
  have hl := slice_log (x := (T:ℝ)) (by exact_mod_cast hT)
  have hx : 1/4 ≤ (sliceWidth T : ℝ)^2 := by nlinarith [(slice_width hT).1]
  refine compare_factor hp hT hg hx (by positivity) ?_
  rw [hp.power_two.mpr ⟨g,he,hg⟩,← mul_pow,pow_two]
  have hb : (k:ℝ) + 2 ≤ (D+2) * Real.log (2 + (T:ℝ)) := by linarith
  exact mul_le_mul (by linarith) hb (by positivity) (by linarith)

end TetrominoDeposition.LineVariance.AncestorGain
