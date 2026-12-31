/-
Le Chen. Square bounds for the translated strip differences. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripFourth

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {μ : Measure Catalogue} [IsProbabilityMeasure μ]
  {X Y K : Catalogue → ℝ} {B C : ℝ} {S T : Set ℤ} {i j : ℤ} {W L : ℕ}

def finiteFourth (D : ℤ → Catalogue → ℝ) (J : Finset ℤ) (x : Catalogue) :=
  ENNReal.ofReal ((∑ i ∈ J, D i x ^ 2)^2)

def supFourth (D : ℤ → Catalogue → ℝ) (x : Catalogue) :=
  ⨆ J, finiteFourth D J x

lemma finiteFourth_meas {D : ℤ → Catalogue → ℝ} (hm : ∀ i, Measurable (D i))
    (J : Finset ℤ) : Measurable (finiteFourth D J) :=
  ((Finset.measurable_fun_sum J (fun i _ => (hm i).pow_const 2)).pow_const 2).ennreal_ofReal

lemma fourth_directed (D : ℤ → Catalogue → ℝ) : Directed (· ≤ ·) (finiteFourth D) := by
  have h : Monotone (finiteFourth D) := by
    intro A J ha x
    apply ENNReal.ofReal_le_ofReal
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_le_sum_of_subset_of_nonneg ha fun _ _ _ => sq_nonneg _) _
  exact fun A J => ⟨A ∪ J,h Finset.subset_union_left,h Finset.subset_union_right⟩

lemma supFourth_bound (hi : iIndepFun wholeRow μ) (hx : Measurable X)
    (hb : ∀ᵐ x ∂μ, |X x| ≤ 2*B) (W : ℕ) :
    (∫⁻ x, supFourth (stripDiff μ W X) x ∂μ) ≤ ENNReal.ofReal (96*B^4) := by
  unfold supFourth
  rw [lintegral_iSup_directed (fun J =>
    (finiteFourth_meas (stripDiff_meas μ W hx) J).aemeasurable) (fourth_directed _)]
  refine iSup_le fun J => ?_
  unfold finiteFourth
  rw [← ofReal_integral_eq_lintegral_ofReal (finite_energy_mem hi hx hb W J).integrable_sq
    (Eventually.of_forall fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (finite_fourth hi hx hb W J)

end Chord

end TetrominoDeposition.Cell
