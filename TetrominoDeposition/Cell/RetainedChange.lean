/-
Le Chen. Restricting the covariance to the retained strips. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.RetainedCancel
public import TetrominoDeposition.Cell.RetainedSum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {μ : Measure Catalogue} [IsProbabilityMeasure μ]
  {V G Y : Catalogue → ℝ} {B : ℝ} {S A C : Set ℤ} {i : ℤ} {W K : ℕ}

lemma retained_change (hi : iIndepFun wholeRow μ)
    (hs : S ⊆ A) (hd : S ∩ C = ∅)
    (hv : Measurable V) (hb : ∀ᵐ x ∂μ, |V x| ≤ B)
    (hz : (∫ x, V x ∂μ) = 0) (hg : MemLp G 2 μ) :
    pairing μ G V - pairing μ G (rowBand μ A C V) =
      pairing (μ.prod μ) (G ∘ Prod.fst - G ∘ selectRows S)
        ((V - rowBand μ A C V) ∘ Prod.fst) := by
  have hf : MeasurePreserving Prod.fst (μ.prod μ) μ := measurePreserving_fst
  have hr := row_mem (hv.sub (band_meas μ A C hv)) (residual_bound hi A C hb)
  rw [pairing_sub_left (hg.comp_measurePreserving hf)
    (hg.comp_measurePreserving (select_mp hi S)) (hr.comp_measurePreserving hf),
    retained_cancel hi hs hd hv hb hz hg,sub_zero,
    ← pairing_sub_right hg (row_mem hv hb) (row_mem (band_meas μ A C hv) (band_bound hi A C hb))]
  simp only [pairing,comp_apply]
  rw [integral_fun_fst (fun x => G x * (V - rowBand μ A C V) x),probReal_univ,one_smul]

lemma retained_cost {Δ : Catalogue × Catalogue → ℝ}
    (hΔ : MemLp Δ 2 (μ.prod μ)) (hy : MemLp Y 2 μ)
    (he : (∫ x, Y x^2 ∂μ) ≤ ∫ x, V x^2 ∂μ) :
    |pairing (μ.prod μ) Δ (Y ∘ Prod.fst)|^2 ≤
      (∫ p, Δ p^2 ∂μ.prod μ) * (∫ x, V x^2 ∂μ) := by
  have hf : MeasurePreserving Prod.fst (μ.prod μ) μ := measurePreserving_fst
  apply pairing_bound hΔ (hy.comp_measurePreserving hf) le_rfl
  change (∫ p : Catalogue × Catalogue, Y p.1^2 ∂μ.prod μ) ≤ ∫ x, V x^2 ∂μ
  rw [integral_fun_fst (fun x => Y x^2),probReal_univ,one_smul]
  exact he

end Chord

end TetrominoDeposition.Cell
