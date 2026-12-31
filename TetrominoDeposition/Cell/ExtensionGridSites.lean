/-
Le Chen. Sites and paths for the extension. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.ExtensionGridRound
public import TetrominoDeposition.Cell.GapRoom

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace ExtensionGrid

variable {g : ℝ → ℝ} {a u S W L η X D : ℝ}

lemma index_bound {i : ℤ} (hD : 0 < D) (hW : 0 < W)
    (hη : 0 < η) (h₁ : η ≤ 1) (hr : η*D ≤ W)
    (hi : |(i:ℝ)| * (W/4) ≤ |X|+W) :
    |(i:ℝ)| ≤ (8/η)*(1+|X|/D) := by
  have hn : |X|/W ≤ |X|/(η*D) :=
    div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hr
  calc
    _ ≤ 4*(1+|X|/W) := by
      apply le_of_mul_le_mul_right _ hW
      rw [mul_assoc,add_mul,div_mul_cancel₀ _ hW.ne']
      linarith only [hi]
    _ ≤ 4*(1+|X|/(η*D)) := by gcongr
    _ ≤ 8*(1/η+|X|/(η*D)) := by
      exact mul_le_mul (by norm_num) (add_le_add_left ((one_le_div hη).mpr h₁) _)
        (by positivity) (by norm_num)
    _ = _ := by field_simp

lemma sites (hv : ConvexOn ℝ univ g) (he : ∀ y, g (-y) = g y)
    (hu : |u| < a) (hl : 0 < L) (hs : 0 < S) (hw : 8 ≤ width g a L u S)
    (hD : 0 < D) (hη : 0 < η) (h₁ : η ≤ 1) (hr : η*D ≤ width g a L u S)
    (X : ℝ) :
    ∃ z : ℤ, let y := fun j : ℤ => z+j*⌈width g a L u S/4⌉
      ∀ x : ℤ, ∃ i : ℤ,
        |(i:ℝ)| ≤ (8/η)*(1+|(x:ℝ)-X|/D) ∧
        tiltLoss g a L ((x:ℝ)-y i) u ≤ S := by
  let I := allowed g a L u S
  let C := (sInf I+sSup I)/2
  obtain ⟨z,hz⟩ := rounding hw X C
  refine ⟨z,?_⟩
  intro y x
  obtain ⟨i,hi,hm⟩ := hz x
  refine ⟨i,index_bound hD (by linarith) hη h₁ hr hi,?_⟩
  rw [← loss_iff hv ((abs_nonneg _).trans_lt hu),allowed_interval hv he hu hl hs]
  change sInf I ≤ (x:ℝ)-y i ∧ (x:ℝ)-y i ≤ sSup I
  change |(x:ℝ)-y i-(sInf I+sSup I)/2| ≤ (sSup I-sInf I)/2 at hm
  obtain ⟨h₂,h₃⟩ := abs_le.mp hm
  constructor <;> linarith only [h₂,h₃]

end ExtensionGrid

end TetrominoDeposition.Cell
