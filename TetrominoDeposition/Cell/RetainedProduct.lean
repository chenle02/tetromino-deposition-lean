/-
Le Chen. Restricting the covariance to the retained strips. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.RetainedRows

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {μ : Measure Catalogue} [IsProbabilityMeasure μ]
  {V G Y : Catalogue → ℝ} {B : ℝ} {S A C : Set ℤ} {i : ℤ} {W K : ℕ}

lemma retained_product (hi : iIndepFun wholeRow μ) (S : Set ℤ)
    (hg : MemLp G 2 μ) (hy : MemLp Y 2 μ) :
    pairing (μ.prod μ) (G ∘ selectRows S) (Y ∘ Prod.fst) =
      pairing μ (rowMean μ S G) Y := by
  have hf : MeasurePreserving Prod.fst (μ.prod μ) μ := measurePreserving_fst
  have hp := (hg.comp_measurePreserving (select_mp hi S)).integrable_mul
    (hy.comp_measurePreserving hf)
  unfold pairing
  rw [integral_prod (fun p => (G ∘ selectRows S) p * (Y ∘ Prod.fst) p) hp]
  simp only [comp_apply,selectRows,rowMean,integral_mul_const]

lemma retained_zero (hi : iIndepFun wholeRow μ) (hg : MemLp G 2 μ)
    (hv : Measurable V) (hb : ∀ᵐ x ∂μ, |V x| ≤ 2*B) (W : ℕ)
    (ho : i ∉ shifts K) :
    pairing (μ.prod μ) (G ∘ selectRows (retainedRows W K))
      (stripDiff μ W V i ∘ Prod.fst) = 0 := by
  rw [retained_product hi _ hg
    (row_mem (stripDiff_meas μ W hv i) (stripDiff_bound hi W hb i))]
  exact strip_test hi hv hb (rowMean_int hi _ (hg.integrable one_le_two))
    (sees_mono (rowMean_sees _ _ _) (retained_omits W ho))

end Chord

end TetrominoDeposition.Cell
