module

public import TetrominoDeposition.Ordered.Factors
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F] {J b : ℕ}
  {P m : Measure Ω} {ν : Measure F} {w : Weights Ω} {B : Blocks Ω F J b}
  {U : Set Ω} {K θ : ℝ}

/-- Appending a radius to the visited indices. The indicator of a stop
pays for the surviving trials via the change of measure. -/
lemma extend_score [IsFiniteMeasure m] {E T : Set Ω}
    (he : MeasurableSet E) (ht : MeasurableSet T) (hu : MeasurableSet U)
    (ha : 1 < θ) (hk : (θ - 1) * K ≤ 1 / 2)
    {f : Ω → ℝ} (hf : Integrable f m) (hn : ∀ x, 0 ≤ f x)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ x, f x ≤ C)
    (htr : (∫ x in U ∩ T, f x ∂m) ≤ K * ∫ x in E, f x ∂m)
    (g : Ω → ℝ) (hg : Integrable g m)
    (hgdef : ∀ x, g x = (if x ∈ E then 0 else if x ∈ T then θ else 1) * f x) :
    (∫ x, g x ∂m) ≤ (∫ x, f x ∂m) + (θ - 1) * C * m.real Uᶜ := by
  have hd : 0 ≤ θ - 1 := sub_nonneg.mpr ha.le
  have hp (x : Ω) : g x + E.indicator f x ≤
      f x + (θ - 1) * (U ∩ T).indicator f x +
      ((θ - 1) * C) * Uᶜ.indicator (fun _ => (1 : ℝ)) x := by
    rw [hgdef]
    have h₁ := mul_nonneg hd (hn x)
    have h₂ := mul_le_mul_of_nonneg_left (hb x) hd
    have h₃ := mul_nonneg hd hc
    by_cases xe : x ∈ E <;> by_cases xt : x ∈ T <;> by_cases xu : x ∈ U <;>
      simp only [indicator, mem_inter_iff, mem_compl_iff, xe, xt, xu, ite_true,
        ite_false, not_true, not_false_eq_true, true_and, false_and] <;> linarith
  have h1 := hf.indicator he
  have h2 := (hf.indicator (hu.inter ht)).const_mul (θ - 1)
  have h3 := ((integrable_const (1 : ℝ) (μ := m)).indicator hu.compl).const_mul ((θ - 1) * C)
  have hi := integral_mono (hg.add h1) ((hf.add h2).add h3) hp
  rw [integral_add' hg h1, integral_add' (hf.add h2) h3, integral_add' hf h2,
    integral_const_mul, integral_const_mul, integral_indicator he,
    integral_indicator (hu.inter ht), integral_indicator_const (1 : ℝ) hu.compl, smul_eq_mul, mul_one] at hi
  have hpos : 0 ≤ ∫ x in E, f x ∂m := integral_nonneg hn
  have hcost : (θ - 1) * (∫ x in U ∩ T, f x ∂m) ≤ ∫ x in E, f x ∂m := by
    apply (mul_le_mul_of_nonneg_left htr hd).trans
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hpos (by linarith)
  linarith

end TetrominoDeposition.Ordered
