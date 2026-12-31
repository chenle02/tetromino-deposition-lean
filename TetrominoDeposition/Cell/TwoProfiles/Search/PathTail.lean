/-
Le Chen. Tails of a sum along the backward path of safe steps, on the enlarged clock space.
Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.TwoProfiles.Search.Coins
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace TetrominoDeposition.Cell.TwoProfiles

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {F : Catalogue × ℝ → ℤ × ℤ} {s : Time} {g : ℤ × ℤ → ℝ}

/-- The backward path of safe steps read on the enlarged space. -/
def onSpace (F : Catalogue × ℝ → ℤ × ℤ) (s : Time) (g : ℤ × ℤ → ℝ) (N : Ω → Counts)
    (M : Ω → Bits) (j : ℕ) (y : ℤ) (p : Ω × (ℕ → ℝ)) : ℤ × ℝ :=
  pathFrom (safeStep F s) s g j (catOf N M p.1) (firstCoins j p.2) y

lemma onSpace_meas (hm : MarkedClocks α P N M) (hF : Measurable F) (j : ℕ) (y : ℤ) :
    Measurable (onSpace F s g N M j y) :=
  (path_meas (safeStep_meas hF) j y).comp (cat_coins_preserving hm j).measurable

/-- If one chosen step has E e^g ≤ r, the sum over j windows is at least a
with probability at most e^{-a} rʲ. -/
theorem path_tail (hm : MarkedClocks α P N M) (hF : Measurable F)
    (hloc : ∀ x x' θ, atCut s x = atCut s x' → F (x, θ) = F (x', θ))
    (hD : ∀ᵐ p ∂(P.prod coins),
      (F (readStep N M 0 p)).2 ∈ weightsAt (N p.1) (marks (M p.1)) 0 s (F (readStep N M 0 p)).1 0)
    {r : ℝ} (hi : Integrable (fun p => exp (g (F (readStep N M 0 p)))) (P.prod coins))
    (hr : (∫ p, exp (g (F (readStep N M 0 p))) ∂(P.prod coins)) ≤ r) (j : ℕ) (y : ℤ) (a : ℝ) :
    (P.prod coins).real {p | a ≤ (onSpace F s g N M j y p).2} ≤ exp (-a) * r ^ j := by
  have : IsProbabilityMeasure (catLaw P N M) := catLaw_prob hm
  have hr0 : 0 ≤ r := (integral_nonneg fun p => (exp_pos _).le).trans hr
  obtain ⟨m1, m2⟩ := safeStep_moment hm hF 0 hD (fun zq => exp (g zq))
  have hR : ∫⁻ q, ENNReal.ofReal (exp (g (safeStep F s q))) ∂((catLaw P N M).prod coinLaw) ≤
      ENNReal.ofReal r := by
    rw [← ofReal_integral_eq_lintegral_ofReal (m1.mpr hi)
      (Filter.Eventually.of_forall fun q => (exp_pos _).le), m2]
    exact ENNReal.ofReal_le_ofReal hr
  have hp := path_moment (catLaw P N M) (catLaw_cut hm s) (catLaw_shift hm) (safeStep_meas hF)
    (safeStep_local hloc) hR j y
  have hE : Measurable (fun p : Ω × (ℕ → ℝ) =>
      ENNReal.ofReal (exp (onSpace F s g N M j y p).2)) :=
    ENNReal.measurable_ofReal.comp (measurable_exp.comp (onSpace_meas hm hF j y).snd)
  have hEq : Measurable (fun q : Catalogue × (Fin j → ℝ) =>
      ENNReal.ofReal (exp (pathFrom (safeStep F s) s g j q.1 q.2 y).2)) :=
    ENNReal.measurable_ofReal.comp (measurable_exp.comp (path_meas (safeStep_meas hF) j y).snd)
  have h1 : ∫⁻ p, ENNReal.ofReal (exp (onSpace F s g N M j y p).2) ∂(P.prod coins) ≤
      ENNReal.ofReal (r ^ j) := by
    rw [ENNReal.ofReal_pow hr0]
    exact ((cat_coins_preserving hm j).lintegral_comp hEq).trans_le hp
  have h2 := (mul_meas_ge_le_lintegral hE (ENNReal.ofReal (exp a))).trans h1
  have h3 : (P.prod coins) {p | a ≤ (onSpace F s g N M j y p).2} ≤
      (P.prod coins) {p | ENNReal.ofReal (exp a) ≤
        ENNReal.ofReal (exp (onSpace F s g N M j y p).2)} :=
    measure_mono fun p hp => ENNReal.ofReal_le_ofReal (exp_le_exp.mpr hp)
  have h4 := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((mul_le_mul_right h3 (ENNReal.ofReal (exp a))).trans h2)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos a).le,
    ENNReal.toReal_ofReal (pow_nonneg hr0 j)] at h4
  rw [exp_neg, inv_mul_eq_div, le_div_iff₀ (exp_pos a), mul_comm]
  exact h4

end TetrominoDeposition.Cell.TwoProfiles
