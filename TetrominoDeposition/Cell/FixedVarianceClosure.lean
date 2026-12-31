/-
Le Chen. Variance and the physical scale at fixed fraction. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.FixedVarianceUpper
public import TetrominoDeposition.Cell.FixedVarianceLower
public import TetrominoDeposition.Cell.FixedVarianceSquare

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical Endgame

open FixedVariance

universe u

/-- The scale constants and the real time threshold apply to every
realization of the clocks and every admissible flat solution. -/
theorem fixedVariance : FixedVariance.{u} := by
  intro α v B _ hl hd htwo
  obtain ⟨c,t₁,hc,hlo⟩ := lower hl htwo
  obtain ⟨C,t₂,hC,hup⟩ := upper hl hd
  let T := max 1 (max t₁ t₂)
  have hT : 1 ≤ T := le_max_left _ _
  have h₁ : t₁ ≤ T := (le_max_left t₁ t₂).trans (le_max_right _ _)
  have h₂ : t₂ ≤ T := (le_max_right t₁ t₂).trans (le_max_right _ _)
  refine ⟨min c (c^2), C, T, by positivity, hC, hT, ?_⟩
  intro Ω _ P _ N M hm
  constructor
  · intro t ht y
    obtain ⟨hb,hi,hu⟩ := hup Ω P N M hm t (h₂.trans ht) y
    exact ⟨site_integrable hm t y,
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hb.le).trans
        (hlo Ω P N M hm t (h₁.trans ht) y),hi,hu⟩
  · intro H hH t ht
    have he := Real.coe_toNNReal t (zero_le_one.trans (hT.trans ht))
    have hs : T ≤ (t.toNNReal:ℝ) := ht.trans_eq he.symm
    have hflat := (flat_score hm hH).mono (fun ω hw => hw 0 t.toNNReal)
    obtain ⟨hb,hi,hu⟩ := hup Ω P N M hm _ (h₂.trans hs) 0
    have hh := square (site_integrable hm _ 0) hflat hb hc
      (hlo Ω P N M hm _ (h₁.trans hs) 0) hi hu
    rw [he] at hh
    exact hh

end TetrominoDeposition.Cell
