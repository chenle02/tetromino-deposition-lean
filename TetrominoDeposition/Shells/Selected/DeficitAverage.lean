/-
Le Chen. The spatial search loses at most half the one-site deficit. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.DeficitRadius
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)

variable {μ : Measure AxisZ} [IsProbabilityMeasure μ] {G : ℤ → AxisZ → ℝ} {Q : AxisZ → ℝ}
  {c C B y : ℝ} {J : Set ℤ} {i : ℤ}

lemma deficit_average (hc : 0 < c) (hC : 0 < C) (hB : 0 < B) (ho : Oscillation μ G C)
    (hJ : Short J (deficit_radius c C*B^2)) (hi : i ∈ J)
    (hG : Integrable (G i) μ) (hQ : Integrable Q μ)
    (hq : ∀ X, ∃ j ∈ J, Q X = G j X) (hd : c*B ≤ y - (∫ X, G i X ∂μ)) :
    c/2 ≤ ∫ X, (y-Q X)/B ∂μ := by
  obtain ⟨Z,hz,he,hu⟩ := deficit_osc hc hC hB ho hJ hi
  have hh : (∫ X, Q X ∂μ) ≤ ∫ X, G i X + Z X ∂μ := by
    refine integral_mono_ae hQ (hG.add hz) ?_
    filter_upwards [hu] with X hX
    obtain ⟨j,hj,eq⟩ := hq X
    change Q X ≤ G i X + Z X
    rw [eq]
    linarith only [(le_abs_self _).trans (hX j hj)]
  rw [integral_add hG hz] at hh
  rw [integral_div,integral_sub (integrable_const _) hQ,integral_const,probReal_univ,one_smul,
    le_div_iff₀ hB]
  linarith only [hd,hh,he]

end TetrominoDeposition.Shells.Selected
