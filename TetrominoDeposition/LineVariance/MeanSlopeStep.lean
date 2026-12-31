/-
T:line-variance. Average first over the independent prefix, then over one letter. Book,
Chapters 8 and 12.
-/
module

public import TetrominoDeposition.LineVariance.MeanSlopeCover

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped Classical

namespace TetrominoDeposition.LineVariance

open Graphical TetrominoDeposition.Ring

namespace MeanSlope

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ] {θ : ℝ}

/-- The last letter is independent of the preceding n. Fubini leaves
the integral over that letter on the outside. -/
lemma last_letter (μ : Measure Mark) [IsProbabilityMeasure μ] (n : ℕ) (θ : ℝ)
    (x : ZMod L) :
    laplace L μ θ (fun h => h x) (n+1) =
      ∫ b, after L μ θ n x b ∂letterLaw L μ := by
  let F := fun w : List (Letter L) => Real.exp (θ * run w 0 x)
  change avg L μ (n+1) F = _
  rw [avg_add (letters L μ)]
  simp_rw [avg_one (letters L μ)]
  unfold avg
  rw [integral_integral_swap Integrable.of_finite]
  simp only [F, run_snoc, after, laplace]

/-- Each written offset gives one anchor. Distinct offsets cannot
cover the same site at that anchor, including across the seam. -/
private lemma one_anchor (hL : 9 ≤ L) (hθ : |θ| = Real.sqrt (interactionMass μ) / 4)
    (n : ℕ) (x a : ZMod L) (g : Mark) :
    let M := laplace L μ θ (fun h => h x) n
    after L μ θ n x (a,g) ≤ M +
      ∑ j ∈ footprint g, if a = x - (j : ZMod L) then costAt μ θ g * M else 0 := by
  intro M
  by_cases hc : ∃ j ∈ footprint g, a + (j : ZMod L) = x
  · obtain ⟨j, hj, he⟩ := hc
    rw [Finset.sum_eq_single_of_mem j hj, ite_eq_left (eq_sub_iff_add_eq.mpr he)]
    · have hb := covered hL hθ n a hj
      rw [he, add_mul, one_mul] at hb
      exact hb
    · intro i hi hij
      refine ite_eq_right fun ha => hij ?_
      exact Landing.ring_separate a (fits hL g) hi hj ((eq_sub_iff_add_eq.mp ha).trans he.symm)
  · push Not at hc
    rw [Finset.sum_eq_zero (fun j hj => ite_eq_right (fun he => hc j hj
      (eq_sub_iff_add_eq.mp he))), add_zero]
    have he (h : Surface L) := off_foot (a,g) h x hc
    simp only [after, M, laplace, he, le_refl]

private lemma anchor_integral (a : ZMod L) (c : ℝ) :
    (∫ b, if b = a then c else 0 ∂uniformOn univ) = c / (L : ℝ) := by
  have he : (fun b => if b = a then c else 0) = ({a} : Set (ZMod L)).indicator (fun _ => c) := by
    ext b
    simp only [indicator_apply, mem_singleton_iff]
  rw [he, integral_indicator_const _ (measurableSet_singleton a), smul_eq_mul,
    measureReal_def, uniformOn_univ, Measure.count_singleton, ZMod.card, ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_natCast]
  ring

/-- Sum over the w covering anchors. The cost p for the vertical
remainder is allowed once per mark, even at an interacting mark. -/
private lemma per_mark (μ : Measure Mark) [IsProbabilityMeasure μ] (θ : ℝ) (g : Mark) :
    ((footprint g).card : ℝ) * costAt μ θ g ≤
      θ * (if Cell.interacting g then 0 else ((piece g.1).card : ℝ)) +
      interactionMass μ + (15/2) * (if Cell.interacting g then (Landing.width g : ℝ) else 0) := by
  rw [(catalogueCost g).2.2.1]
  by_cases hg : Cell.interacting g
  · simp only [costAt, hg, ite_true, mul_zero, zero_add]
    linarith only [(mass_bounds μ).1]
  · simp [costAt, hg, (vertical_data g hg).1]

private lemma anchor_average (hL : 9 ≤ L)
    (hθ : |θ| = Real.sqrt (interactionMass μ) / 4) (n : ℕ) (x : ZMod L) (g : Mark) :
    let M := laplace L μ θ (fun h => h x) n
    (∫ a, after L μ θ n x (a,g) ∂uniformOn univ) ≤
      M + (θ * (if Cell.interacting g then 0 else ((piece g.1).card : ℝ)) +
        interactionMass μ + (15/2) * (if Cell.interacting g then (Landing.width g : ℝ) else 0)) *
          (M / (L : ℝ)) := by
  intro M
  let f := fun j : ℤ => fun a : ZMod L =>
    if a = x - (j : ZMod L) then costAt μ θ g * M else 0
  calc
    _ ≤ ∫ a, M + ∑ j ∈ footprint g, f j a ∂uniformOn univ :=
      integral_mono Integrable.of_finite Integrable.of_finite fun a => one_anchor hL hθ n x a g
    _ = M + ((footprint g).card : ℝ) * costAt μ θ g * (M / (L : ℝ)) := by
      rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const,
        probReal_univ, one_smul, integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
      simp only [f, anchor_integral, Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right (per_mark μ θ g)
      (div_nonneg (column_nonneg L μ n θ x) (Nat.cast_nonneg _)))

lemma step (hL : 9 ≤ L) (hθ : |θ| = Real.sqrt (interactionMass μ) / 4)
    (n : ℕ) (x : ZMod L) :
    laplace L μ θ (fun h => h x) (n+1) ≤
      (1 + (θ * verticalRate μ + interactionMass μ + 15 * interactionWidth μ / 2) / L) *
        laplace L μ θ (fun h => h x) n := by
  let M := laplace L μ θ (fun h => h x) n
  let v := fun g : Mark => if Cell.interacting g then 0 else ((piece g.1).card : ℝ)
  let w := fun g : Mark => if Cell.interacting g then (Landing.width g : ℝ) else 0
  rw [last_letter, letterLaw, integral_prod_symm _ Integrable.of_finite]
  calc
    _ ≤ ∫ g, M + (θ * v g + interactionMass μ + (15/2) * w g) * (M / (L : ℝ)) ∂μ :=
      integral_mono Integrable.of_finite Integrable.of_finite (anchor_average hL hθ n x)
    _ = _ := by
      rw [integral_add Integrable.of_finite Integrable.of_finite,
        integral_mul_const, integral_add Integrable.of_finite Integrable.of_finite,
        integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
        integral_const_mul, integral_const, integral_const, probReal_univ, one_smul, one_smul]
      change M + (θ * verticalRate μ + interactionMass μ + 15/2 * interactionWidth μ) *
        (M / (L : ℝ)) = _
      unfold M
      ring

end MeanSlope

theorem countExpStep : CountExpStep := by
  intro L _ hL μ _ θ hθ n x
  exact MeanSlope.step hL hθ n x

end TetrominoDeposition.LineVariance
