/-
Le Chen. Uniform linear bound on the expected total height from the incoming search. Book,
Chapters 6 and 17.
-/
module

public import TetrominoDeposition.Ring.SearchClosure
public import TetrominoDeposition.Ring.CostTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Stream L}

/-- Use a fixed column to avoid a logarithmic cost for the maximum. -/
lemma depth_mean_cost (ha : Admissible L μ) (h : IID P (letterLaw L μ) Z) (k : ℕ) :
    (L:ℝ) * expectedHeight L μ k ≤ 96 * Real.exp 1 * k := by
  let b := 24 * Real.exp 1 * k / L
  let E (ω : Ω) := Real.exp (depth .output (((List.range k).map (Z ω)).map Prod.fst) 0)
  have he : Integrable E P ∧ (∫ ω, E ω ∂P) ≤ Real.exp b := by
    simpa only [E,b,slice,zero_add,List.map_map,comp_def] using
      (count_depth h.anchors .output 0 k 0).2.2
  let H (ω : Ω) := height (Z ω) k 0
  have hi : Integrable H P := prefix_integrable h k (fun p => p 0)
  have he' : (∫ ω, H ω / 4 - b + 1 ∂P) ≤ ∫ ω, E ω / Real.exp b ∂P := by
    have hI : Integrable (fun ω => H ω / 4 - b + 1) P :=
      ((hi.div_const 4).sub (integrable_const b)).add (integrable_const _)
    refine integral_mono_ae hI (he.1.div_const _) ?_
    filter_upwards [h.fits_ae ha] with ω hw
    refine (Real.add_one_le_exp _).trans ?_
    rw [Real.exp_sub]
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4),mul_comm]
    exact flat_depth (hw k) 0
  have hs : Integrable (fun ω => H ω / 4 - b) P := (hi.div_const 4).sub (integrable_const _)
  rw [integral_add hs (integrable_const _),integral_sub (hi.div_const _) (integrable_const _),
    integral_div 4 H,integral_div _ E,integral_const,integral_const,probReal_univ,one_smul,one_smul] at he'
  have he'' := he'.trans ((div_le_one (Real.exp_pos b)).mpr he.2)
  rw [← column_expectation ha h k 0]
  change (L:ℝ) * (∫ ω, H ω ∂P) ≤ _
  have h₁ : (∫ ω, H ω ∂P) / 4 ≤ b := by linarith only [he'']
  have h₂ := (le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos L) : (0:ℝ) < L)).mp h₁
  linarith only [h₂]

end TetrominoDeposition.Ring
