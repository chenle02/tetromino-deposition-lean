/-
Le Chen. Variance and the physical scale at fixed fraction. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.FixedVarianceFlat
public import TetrominoDeposition.Cell.FixedVarianceRough
public import TetrominoDeposition.Cell.FixedVarianceRadius

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace FixedVariance

universe u

lemma lower {α : unitInterval} {B : ℝ → ℝ} (hl : Tendsto B atTop atTop)
    (htwo : TwoProfileBounds.{u} α B) :
    ∃ c t₁ : ℝ, 0 < c ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (N : Ω → Counts) (M : Ω → Bits),
      MarkedClocks α P N M → ∀ t : Time, t₁ ≤ (t:ℝ) → ∀ y : ℤ,
        c * B t ≤ deviation P (S N M t y) := by
  obtain ⟨σ,hσ,c,C,t₀,hc,hC,hh⟩ := htwo
  have hd : 0 < c/(4*C) := by positivity
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((hl.const_mul_atTop hd).eventually_ge_atTop 1)
  refine ⟨c*(c/(4*C))/4,max T t₀,by positivity,?_⟩
  intro Ω _ P _ N M hm t ht y
  have hr : 1 ≤ c / (4*C) * B t := hT _ (le_trans (le_max_left _ _) ht)
  have hb := pos_of_mul_pos_right (zero_lt_one.trans_le hr) hd.le
  rw [same_dev (site_law hm t y)]
  refine radius_lower hc hC hb hr ?_
  intro m h₁
  obtain ⟨hg,hz⟩ := hh Ω P N M hm t ((le_max_right _ _).trans ht)
  let G := fun (i : ℤ) (p : Ω × Profile ℝ) => height (N p.1) (M p.1) t i p.2
  let H := fun (i : ℤ) (p : Ω × Profile ℝ) => height (N p.1) (M p.1) t i 0
  exact (hg m h₁).2.trans (rough G H (C/B t) (∫ ω, S N M t 0 ω ∂P)
    (deviation P (S N M t 0)) (fun i => prod_cost hm t i σ) hz m (hg m h₁).1)

end FixedVariance

end TetrominoDeposition.Cell
